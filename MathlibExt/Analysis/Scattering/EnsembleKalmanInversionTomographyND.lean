/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Probability.BayesianInverse.EnsembleKalman
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Continuous-time ensemble Kalman inversion for linear tomography (`∀` dimension)

Track V, rung V2. Ensemble Kalman inversion (EKI) for a linear tomographic forward map
`A : X → Y` (for instance a Born or Radon matrix on a voxel grid of any dimension) with data
`y = A u† + η` and noise covariance `Γ`. Writing `W = Γ^{-1/2}` for a whitening map, all results
are stated for the **whitened** forward map `G = W A : X →L[ℝ] Z` and data `z = W y`, so that the
Mahalanobis inner product `⟨a, Γ⁻¹ b⟩` is the plain inner product `⟨W a, W b⟩` of `Z`. Any
positive invertible `Γ` reduces to this form.

The continuous-time (mean-field-in-time) EKI flow of Schillings and Stuart (*Analysis of the
ensemble Kalman filter for inverse problems*, SIAM J. Numer. Anal. 55 (2017), arXiv:1602.02020,
equation (6)) is

`du⁽ʲ⁾/dt = (1/J) Σₖ ⟨G(u⁽ᵏ⁾ - ū), z - G u⁽ʲ⁾⟩ (u⁽ᵏ⁾ - ū)`,

the `ekiField` below.

## Relation to the incumbent

`MathlibExt.Probability.BayesianInverse.EnsembleKalman` already proves the **discrete-time**
invariant-subspace property (`eki_mem_span`), the best-approximation lower bound
(`infDist_le_dist_ensembleMean`) and, for the continuous-time noise-free flow, the entrywise spread
bound `|E_{lj}(t)| ≤ J/(2t)` (`eki_ensemble_collapse`). This file reuses its `ensembleMean` and
`ensembleMean_mem` and proves what is new:

* `mem_of_flow` (**continuous-time affine invariance**): for every subspace `S` with an orthogonal
  projection, if `u⁽ʲ⁾(a) - m ∈ S` for all `j`, then `u⁽ʲ⁾(t) - m ∈ S` on the whole time interval.
  With `m = ū(a)` and `S` the span of the initial deviations (`mem_mean_add_span_dev`) this is
  `u⁽ʲ⁾(t) ∈ ū(0) + span{u⁽ᵏ⁾(0) - ū(0)}`. Proof by Grönwall on the projection onto `Sᗮ`.
* `hasDerivAt_residualEnergy`, `residualEnergy_antitoneOn` (**Lyapunov decay**, Schillings–Stuart
  Theorem 2): `V(t) = (1/J) Σⱼ ‖G u⁽ʲ⁾(t) - z‖²` has derivative
  `-(2/J²) Σⱼ Σₖ ⟨G(u⁽ᵏ⁾ - ū), z - G u⁽ʲ⁾⟩² ≤ 0`, for **any** data `z` (noisy or not).
* `Spread.hasDerivAt_spreadEnergy`, `Spread.spreadEnergy_antitoneOn`: the observed spread
  `(1/J) Σⱼ ‖G(u⁽ʲ⁾ - ū)‖²` has derivative `-(2/J²) Σₖ Σⱼ ⟨G e⁽ᵏ⁾, G e⁽ʲ⁾⟩² ≤ 0`
  (the trace of the incumbent's spread equation `E' = -(2/J)E²`).
* `residual_perp_const`, `norm_perp_le_residual` (**frozen residual**): if `G` maps `S` into a
  subspace `R` of data space, the component of every residual `G u⁽ʲ⁾(t) - z` orthogonal to `R` is
  constant in time; it is a floor no amount of EKI time removes.
* `Noise.norm_mean_residual_sq_le`, `Noise.noisy_mean_residual_le`,
  `Noise.noisy_member_residual_le` (**noise stability**): with noisy data `z` and any clean
  data `z†`, for all `t` in the interval
  `‖G ū(t) - z†‖ ≤ √V(a) + ‖z - z†‖` and `‖G u⁽ʲ⁾(t) - z†‖ ≤ √(J V(a)) + ‖z - z†‖`.
* `exists_local_flow` (**local existence**, Picard–Lindelöf): the field is polynomial, in
  particular `C¹` (`contDiff_ekiField`), so every initial ensemble has a local solution.
* `ekiField_whiten`: the field for `G = W A`, `z = W y` is the `Γ`-weighted field.

## Not attacked

Discrete-time Lyapunov decay; nonlinear forward maps; global existence; convergence of the
projected residual to zero (needs a rank condition on `G` restricted to the ensemble span).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND

open MathlibExt.Probability.BayesianInverse Set
open scoped InnerProductSpace

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {J : ℕ}

/-- **Ensemble deviation** `e⁽ʲ⁾ = u⁽ʲ⁾ - ū`. -/
noncomputable def dev (u : Fin J → X) (j : Fin J) : X := u j - ensembleMean u

/-- **EKI coefficient** `⟨G(u⁽ᵏ⁾ - ū), z - G u⁽ʲ⁾⟩` (whitened inner product). -/
noncomputable def coeff (G : X →L[ℝ] Z) (z : Z) (u : Fin J → X) (j k : Fin J) : ℝ :=
  ⟪G (dev u k), z - G (u j)⟫_ℝ

/-- **Continuous-time EKI vector field** (Schillings–Stuart, arXiv:1602.02020, eq. (6)):
`F(u)⁽ʲ⁾ = (1/J) Σₖ ⟨G(u⁽ᵏ⁾ - ū), z - G u⁽ʲ⁾⟩ (u⁽ᵏ⁾ - ū)`. -/
noncomputable def ekiField (G : X →L[ℝ] Z) (z : Z) (u : Fin J → X) : Fin J → X :=
  fun j ↦ (J : ℝ)⁻¹ • ∑ k, coeff G z u j k • dev u k

/-- **Lyapunov functional** `V(u) = (1/J) Σⱼ ‖G u⁽ʲ⁾ - z‖²` (mean squared whitened residual). -/
noncomputable def residualEnergy (G : X →L[ℝ] Z) (z : Z) (u : Fin J → X) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j, ‖G (u j) - z‖ ^ 2

/-- **Observed ensemble spread** `(1/J) Σⱼ ‖G(u⁽ʲ⁾ - ū)‖²`. -/
noncomputable def spreadEnergy (G : X →L[ℝ] Z) (u : Fin J → X) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j, ‖G (dev u j)‖ ^ 2

/-- **Whitening.** For a forward map `A : X → Y`, a whitening map `W : Y → Z` (`W = Γ^{-1/2}`, so
`⟨a, Γ⁻¹ b⟩ = ⟨W a, W b⟩`) and data `y`, the field for `G = W A`, `z = W y` is the `Γ`-weighted
continuous-time EKI field of Schillings–Stuart. -/
theorem ekiField_whiten {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : X →L[ℝ] Y) (W : Y →L[ℝ] Z) (y : Y) (u : Fin J → X) (j : Fin J) :
    ekiField (W.comp A) (W y) u j =
      (J : ℝ)⁻¹ • ∑ k, ⟪W (A (dev u k)), W (y - A (u j))⟫_ℝ • dev u k := by
  simp only [ekiField, coeff, ContinuousLinearMap.comp_apply, map_sub]

/-! ### Algebra of the ensemble -/

theorem ensembleMean_sub_const (u : Fin J → X) (m : X) (hJ : 0 < J) :
    ensembleMean (fun i ↦ u i - m) = ensembleMean u - m := by
  have hJ' : (J : ℝ) ≠ 0 := by positivity
  simp only [ensembleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hJ',
    one_smul]

theorem sum_dev (u : Fin J → X) : ∑ j, dev u j = 0 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · have hJ' : (J : ℝ) ≠ 0 := by positivity
    simp only [dev, ensembleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hJ', one_smul,
      sub_self]

/-- Deviations lie in `S` as soon as every member lies in `m + S`. -/
theorem dev_mem (S : Submodule ℝ X) {u : Fin J → X} {m : X} (hu : ∀ j, u j - m ∈ S)
    (k : Fin J) : dev u k ∈ S := by
  have hJ : 0 < J := k.pos
  have h : dev u k = (u k - m) - ensembleMean (fun i ↦ u i - m) := by
    rw [ensembleMean_sub_const u m hJ, dev]; abel
  rw [h]
  exact S.sub_mem (hu k) (ensembleMean_mem S hu)

/-- The EKI field takes values in `S` when every member lies in `m + S`. -/
theorem ekiField_mem (S : Submodule ℝ X) (G : X →L[ℝ] Z) (z : Z) {u : Fin J → X} {m : X}
    (hu : ∀ j, u j - m ∈ S) (j : Fin J) : ekiField G z u j ∈ S :=
  S.smul_mem _ (S.sum_mem fun k _ ↦ S.smul_mem _ (dev_mem S hu k))

theorem inner_residual_ekiField (G : X →L[ℝ] Z) (z : Z) (u : Fin J → X) (j : Fin J) :
    ⟪G (u j) - z, G (ekiField G z u j)⟫_ℝ = -((J : ℝ)⁻¹ * ∑ k, coeff G z u j k ^ 2) := by
  have h (k : Fin J) : ⟪G (u j) - z, G (dev u k)⟫_ℝ = -coeff G z u j k := by
    rw [coeff, real_inner_comm, ← inner_neg_right, neg_sub]
  simp only [ekiField, map_smul, map_sum, real_inner_smul_right, inner_sum, h]
  simp only [mul_neg, Finset.sum_neg_distrib, sq]

/-! ### Derivatives along a flow -/

theorem hasDerivAt_ensembleMean {u : ℝ → Fin J → X} {u' : Fin J → X} {t : ℝ}
    (h : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ ensembleMean (u s)) (ensembleMean u') t := by
  unfold ensembleMean
  exact (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_pi.1 h j).const_smul _

theorem hasDerivAt_dev {u : ℝ → Fin J → X} {u' : Fin J → X} {t : ℝ}
    (h : HasDerivAt u u' t) (j : Fin J) :
    HasDerivAt (fun s ↦ dev (u s) j) (dev u' j) t :=
  (hasDerivAt_pi.1 h j).sub (hasDerivAt_ensembleMean h)

/-- **Lyapunov identity** (Schillings–Stuart, arXiv:1602.02020, proof of Theorem 2). Along the
continuous-time EKI flow, for any data `z`,
`dV/dt = -(2/J²) Σⱼ Σₖ ⟨G(u⁽ᵏ⁾ - ū), z - G u⁽ʲ⁾⟩²`. -/
theorem hasDerivAt_residualEnergy (G : X →L[ℝ] Z) (z : Z) {u : ℝ → Fin J → X} {t : ℝ}
    (hu : HasDerivAt u (ekiField G z (u t)) t) :
    HasDerivAt (fun s ↦ residualEnergy G z (u s))
      (-(2 * ((J : ℝ)⁻¹ * (J : ℝ)⁻¹)) * ∑ j, ∑ k, coeff G z (u t) j k ^ 2) t := by
  have hj (j : Fin J) : HasDerivAt (fun s ↦ ‖G (u s j) - z‖ ^ 2)
      (2 * ⟪G (u t j) - z, G (ekiField G z (u t) j)⟫_ℝ) t :=
    ((G.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.1 hu j)).sub_const z).norm_sq
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hj j).const_mul (J : ℝ)⁻¹
  unfold residualEnergy
  convert h using 1
  simp only [inner_residual_ekiField, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **Lyapunov decay**: `V` is nonincreasing along the flow on `[a, b]`. -/
theorem residualEnergy_antitoneOn (G : X →L[ℝ] Z) (z : Z) {u : ℝ → Fin J → X} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (ekiField G z (u t)) t) :
    AntitoneOn (fun s ↦ residualEnergy G z (u s)) (Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) := hasDerivAt_residualEnergy G z (hu t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  rw [(hd t (interior_subset ht)).deriv]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
  · have : 0 ≤ (J : ℝ)⁻¹ * (J : ℝ)⁻¹ := by positivity
    linarith
  · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-! ### Decay of the observed spread -/

namespace Spread

/-- Key identity for the spread: with `E_{jk} = ⟨G e⁽ʲ⁾, G e⁽ᵏ⁾⟩`,
`Σⱼ ⟨G e⁽ʲ⁾, G (dev F)⁽ʲ⁾⟩ = -(1/J) Σⱼ Σₖ E_{jk}²`, for any data `z`. -/
theorem sum_inner_dev_ekiField (G : X →L[ℝ] Z) (z : Z) (u : Fin J → X) :
    ∑ j, ⟪G (dev u j), G (dev (ekiField G z u) j)⟫_ℝ =
      -((J : ℝ)⁻¹ * ∑ j, ∑ k, ⟪G (dev u j), G (dev u k)⟫_ℝ ^ 2) := by
  have hsumG : ∑ j, G (dev u j) = 0 := by rw [← map_sum, sum_dev, map_zero]
  have hE0 (k : Fin J) : ∑ j, ⟪G (dev u j), G (dev u k)⟫_ℝ = 0 := by
    rw [← sum_inner, hsumG, inner_zero_left]
  have hc (j k : Fin J) : coeff G z u j k =
      ⟪G (dev u k), z - G (ensembleMean u)⟫_ℝ - ⟪G (dev u j), G (dev u k)⟫_ℝ := by
    rw [coeff, real_inner_comm (G (dev u k)) (G (dev u j)), ← inner_sub_right]
    congr 1
    simp only [dev, map_sub]
    abel
  have hdevF (j : Fin J) : G (dev (ekiField G z u) j) =
      G (ekiField G z u j) - G (ensembleMean (ekiField G z u)) := by
    rw [dev, map_sub]
  calc ∑ j, ⟪G (dev u j), G (dev (ekiField G z u) j)⟫_ℝ
      = ∑ j, ⟪G (dev u j), G (ekiField G z u j)⟫_ℝ := by
        simp only [hdevF, inner_sub_right, Finset.sum_sub_distrib]
        rw [← sum_inner, hsumG, inner_zero_left, sub_zero]
    _ = ∑ j, (J : ℝ)⁻¹ * ∑ k, (⟪G (dev u k), z - G (ensembleMean u)⟫_ℝ *
          ⟪G (dev u j), G (dev u k)⟫_ℝ - ⟪G (dev u j), G (dev u k)⟫_ℝ ^ 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [ekiField, map_smul, map_sum, real_inner_smul_right, inner_sum, hc]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = (J : ℝ)⁻¹ * (∑ k, ⟪G (dev u k), z - G (ensembleMean u)⟫_ℝ *
          ∑ j, ⟪G (dev u j), G (dev u k)⟫_ℝ - ∑ j, ∑ k, ⟪G (dev u j), G (dev u k)⟫_ℝ ^ 2) := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = -((J : ℝ)⁻¹ * ∑ j, ∑ k, ⟪G (dev u j), G (dev u k)⟫_ℝ ^ 2) := by
        simp only [hE0, mul_zero, Finset.sum_const_zero, zero_sub, mul_neg]

/-- **Spread identity.** Along the flow, the observed spread has derivative
`-(2/J²) Σⱼ Σₖ ⟨G e⁽ʲ⁾, G e⁽ᵏ⁾⟩²`: the trace of the spread equation `E' = -(2/J) E²` behind the
incumbent's `eki_ensemble_collapse`, here for any data `z` (noisy or not). -/
theorem hasDerivAt_spreadEnergy (G : X →L[ℝ] Z) (z : Z) {u : ℝ → Fin J → X} {t : ℝ}
    (hu : HasDerivAt u (ekiField G z (u t)) t) :
    HasDerivAt (fun s ↦ spreadEnergy G (u s))
      (-(2 * ((J : ℝ)⁻¹ * (J : ℝ)⁻¹)) *
        ∑ j, ∑ k, ⟪G (dev (u t) j), G (dev (u t) k)⟫_ℝ ^ 2) t := by
  have hj (j : Fin J) : HasDerivAt (fun s ↦ ‖G (dev (u s) j)‖ ^ 2)
      (2 * ⟪G (dev (u t) j), G (dev (ekiField G z (u t)) j)⟫_ℝ) t :=
    (G.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_dev hu j)).norm_sq
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hj j).const_mul (J : ℝ)⁻¹
  unfold spreadEnergy
  convert h using 1
  rw [← Finset.mul_sum, sum_inner_dev_ekiField]
  ring

/-- **Spread decay**: the observed spread is nonincreasing along the flow on `[a, b]`. -/
theorem spreadEnergy_antitoneOn (G : X →L[ℝ] Z) (z : Z) {u : ℝ → Fin J → X} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (ekiField G z (u t)) t) :
    AntitoneOn (fun s ↦ spreadEnergy G (u s)) (Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) := hasDerivAt_spreadEnergy G z (hu t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  rw [(hd t (interior_subset ht)).deriv]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
  · have : 0 ≤ (J : ℝ)⁻¹ * (J : ℝ)⁻¹ := by positivity
    linarith
  · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _

end Spread

/-! ### Continuous-time invariance -/

theorem norm_ensembleMean_le (v : Fin J → X) : ‖ensembleMean v‖ ≤ ‖v‖ := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [ensembleMean]
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold ensembleMean
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ'.le)]
  calc (J : ℝ)⁻¹ * ‖∑ j, v j‖ ≤ (J : ℝ)⁻¹ * ∑ _j : Fin J, ‖v‖ := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm v j)
    _ = ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hJ'.ne', one_mul]

/-- **Continuous-time invariant affine subspace.** Let `S` be a subspace with an orthogonal
projection (e.g. any finite-dimensional one). If the EKI flow on `[a, b]` starts with every member
in `m + S`, every member stays in `m + S` for all `t ∈ [a, b]`. This holds for any data `z`. The
proof applies Grönwall's inequality to the projections `P_{Sᗮ}(u⁽ʲ⁾(t) - m)`, which satisfy a linear
system with coefficients bounded on the compact interval. -/
theorem mem_of_flow (S : Submodule ℝ X) [S.HasOrthogonalProjection] (G : X →L[ℝ] Z) (z : Z)
    {u : ℝ → Fin J → X} {a b : ℝ} (hu : ∀ t ∈ Icc a b, HasDerivAt u (ekiField G z (u t)) t)
    {m : X} (h0 : ∀ j, u a j - m ∈ S) : ∀ t ∈ Icc a b, ∀ j, u t j - m ∈ S := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · exact fun _ _ j ↦ j.elim0
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  set Q : X →L[ℝ] X := Sᗮ.starProjection with hQdef
  have hQ (v : X) : Q v = 0 ↔ v ∈ S := by
    rw [hQdef, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  let w : ℝ → Fin J → X := fun s j ↦ Q (u s j - m)
  let w' : ℝ → Fin J → X := fun s j ↦ Q (ekiField G z (u s) j)
  have hw (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt w (w' t) t :=
    hasDerivAt_pi.2 fun j ↦
      Q.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_pi.1 (hu t ht) j).sub_const m)
  have hcont : ContinuousOn u (Icc a b) := fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have hcc : Continuous (fun v : Fin J → X ↦ ∑ j, ∑ k, |coeff G z v j k|) := by
    unfold coeff dev ensembleMean
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcc.comp_continuousOn hcont)
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hcjk (t : ℝ) (ht : t ∈ Icc a b) (j k : Fin J) : |coeff G z (u t) j k| ≤ C' := by
    refine le_max_of_le_left ?_
    have h1 : |coeff G z (u t) j k| ≤ ∑ k', |coeff G z (u t) j k'| :=
      Finset.single_le_sum (f := fun k' ↦ |coeff G z (u t) j k'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k)
    have h2 : ∑ k', |coeff G z (u t) j k'| ≤ ∑ j', ∑ k', |coeff G z (u t) j' k'| :=
      Finset.single_le_sum (f := fun j' ↦ ∑ k', |coeff G z (u t) j' k'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h3 := hC t ht
    rw [Function.comp_apply, Real.norm_eq_abs] at h3
    exact h1.trans (h2.trans ((le_abs_self _).trans h3))
  have hQdev (s : ℝ) (k : Fin J) : Q (dev (u s) k) = w s k - ensembleMean (w s) := by
    have e : dev (u s) k = (u s k - m) - ensembleMean (fun i ↦ u s i - m) := by
      rw [ensembleMean_sub_const _ m hJ, dev]; abel
    rw [e, map_sub]
    simp only [ensembleMean, map_smul, map_sum, w]
  have hbound (t : ℝ) (ht : t ∈ Ico a b) : ‖w' t‖ ≤ (2 * C') * ‖w t‖ := by
    have ht' := Ico_subset_Icc_self ht
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    have e : w' t j = (J : ℝ)⁻¹ • ∑ k, coeff G z (u t) j k • (w t k - ensembleMean (w t)) := by
      simp only [w', ekiField, map_smul, map_sum, hQdev]
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ'.le)]
    calc (J : ℝ)⁻¹ * ‖∑ k, coeff G z (u t) j k • (w t k - ensembleMean (w t))‖
        ≤ (J : ℝ)⁻¹ * ∑ _k : Fin J, C' * (2 * ‖w t‖) := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          · exact hcjk t ht' j k
          · calc ‖w t k - ensembleMean (w t)‖ ≤ ‖w t k‖ + ‖ensembleMean (w t)‖ := norm_sub_le _ _
              _ ≤ ‖w t‖ + ‖w t‖ := add_le_add (norm_le_pi_norm _ k) (norm_ensembleMean_le _)
              _ = 2 * ‖w t‖ := by ring
      _ = 2 * C' * ‖w t‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hJ'.ne', one_mul]
          ring
  have h0' : w a = 0 := funext fun j ↦ (hQ _).2 (h0 j)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := w) (f' := w')
    (fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt) h0' hbound
  intro t ht j
  exact (hQ _).1 (congrFun (hzero t ht) j)

/-- **Invariance in `ū(a) + span{u⁽ᵏ⁾(a) - ū(a)}`** (continuous-time form of Iglesias–Law–Stuart
Theorem 2.1 / Schillings–Stuart Lemma 1, affine version): every member of the EKI flow stays in
the initial mean plus the span of the initial deviations. -/
theorem mem_mean_add_span_dev (G : X →L[ℝ] Z) (z : Z) {u : ℝ → Fin J → X} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (ekiField G z (u t)) t) :
    ∀ t ∈ Icc a b, ∀ j,
      u t j - ensembleMean (u a) ∈ Submodule.span ℝ (Set.range (dev (u a))) := by
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range (dev (u a)))
  exact mem_of_flow _ G z hu fun j ↦ Submodule.subset_span ⟨j, rfl⟩

/-! ### The residual component outside the ensemble's data range is frozen -/

/-- **Frozen residual.** If `G` maps `S` into a data subspace `R` and the flow starts in `m + S`,
the component of every residual `G u⁽ʲ⁾(t) - z` orthogonal to `R` does not change in time. -/
theorem residual_perp_const (S : Submodule ℝ X) [S.HasOrthogonalProjection]
    (R : Submodule ℝ Z) [R.HasOrthogonalProjection] (G : X →L[ℝ] Z) (z : Z)
    (hSR : ∀ x ∈ S, G x ∈ R) {u : ℝ → Fin J → X} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (ekiField G z (u t)) t) {m : X}
    (h0 : ∀ j, u a j - m ∈ S) :
    ∀ t ∈ Icc a b, ∀ j, Rᗮ.starProjection (G (u t j) - z) = Rᗮ.starProjection (G (u a j) - z) := by
  intro t ht j
  have hmem := mem_of_flow S G z hu h0
  refine constant_of_has_deriv_right_zero (f := fun s ↦ Rᗮ.starProjection (G (u s j) - z))
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) t ht
  · exact (Rᗮ.starProjection.hasFDerivAt.comp_hasDerivAt s ((G.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.1 (hu s hs) j)).sub_const z)).continuousAt.continuousWithinAt
  · have hs' := Ico_subset_Icc_self hs
    have hR : G (ekiField G z (u s) j) ∈ R := hSR _ (ekiField_mem S G z (hmem s hs') j)
    have h0R : Rᗮ.starProjection (G (ekiField G z (u s) j)) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hR
    exact ((Rᗮ.starProjection.hasFDerivAt.comp_hasDerivAt s ((G.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.1 (hu s hs') j)).sub_const z)).congr_deriv h0R).hasDerivWithinAt

/-- **Residual floor.** Under the hypotheses of `residual_perp_const`, no member's residual ever
drops below the initial residual's component orthogonal to `R`. -/
theorem norm_perp_le_residual (S : Submodule ℝ X) [S.HasOrthogonalProjection]
    (R : Submodule ℝ Z) [R.HasOrthogonalProjection] (G : X →L[ℝ] Z) (z : Z)
    (hSR : ∀ x ∈ S, G x ∈ R) {u : ℝ → Fin J → X} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (ekiField G z (u t)) t) {m : X}
    (h0 : ∀ j, u a j - m ∈ S) (t : ℝ) (ht : t ∈ Icc a b) (j : Fin J) :
    ‖Rᗮ.starProjection (G (u a j) - z)‖ ≤ ‖G (u t j) - z‖ := by
  rw [← residual_perp_const S R G z hSR hu h0 t ht j]
  exact Rᗮ.norm_starProjection_apply_le _

/-! ### Noise stability -/

namespace Noise

/-- The squared residual of the ensemble mean is at most the Lyapunov functional. -/
theorem norm_mean_residual_sq_le (G : X →L[ℝ] Z) (z : Z) (u : Fin J → X) (hJ : 0 < J) :
    ‖G (ensembleMean u) - z‖ ^ 2 ≤ residualEnergy G z u := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hmean : G (ensembleMean u) - z = (J : ℝ)⁻¹ • ∑ j, (G (u j) - z) := by
    simp only [ensembleMean, map_smul, map_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hJ'.ne', one_smul]
  have h1 : ‖G (ensembleMean u) - z‖ ≤ (J : ℝ)⁻¹ * ∑ j, ‖G (u j) - z‖ := by
    rw [hmean, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ'.le)]
    gcongr
    exact norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ ‖G (u j) - z‖)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  calc ‖G (ensembleMean u) - z‖ ^ 2 ≤ ((J : ℝ)⁻¹ * ∑ j, ‖G (u j) - z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (J : ℝ)⁻¹ ^ 2 * (∑ j, ‖G (u j) - z‖) ^ 2 := by ring
    _ ≤ (J : ℝ)⁻¹ ^ 2 * ((J : ℝ) * ∑ j, ‖G (u j) - z‖ ^ 2) := by gcongr
    _ = residualEnergy G z u := by
        unfold residualEnergy
        field_simp

/-- Each member's squared residual is at most `J` times the Lyapunov functional. -/
theorem norm_member_residual_sq_le (G : X →L[ℝ] Z) (z : Z) (u : Fin J → X) (j : Fin J) :
    ‖G (u j) - z‖ ^ 2 ≤ J * residualEnergy G z u := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast j.pos
  unfold residualEnergy
  rw [← mul_assoc, mul_inv_cancel₀ hJ'.ne', one_mul]
  exact Finset.single_le_sum (f := fun i ↦ ‖G (u i) - z‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)

/-- **Noise stability of the ensemble mean.** Run EKI on noisy data `z`; for any clean data `z†`
and every `t ∈ [a, b]`, `‖G ū(t) - z†‖ ≤ √V(a) + ‖z - z†‖`. -/
theorem noisy_mean_residual_le (G : X →L[ℝ] Z) (z zClean : Z) {u : ℝ → Fin J → X} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (ekiField G z (u t)) t) (hJ : 0 < J) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖G (ensembleMean (u t)) - zClean‖ ≤ √(residualEnergy G z (u a)) + ‖z - zClean‖ := by
  have hV := residualEnergy_antitoneOn G z hu ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have h1 : ‖G (ensembleMean (u t)) - z‖ ≤ √(residualEnergy G z (u a)) := by
    have := Real.abs_le_sqrt ((norm_mean_residual_sq_le G z (u t) hJ).trans hV)
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  calc ‖G (ensembleMean (u t)) - zClean‖
      = ‖(G (ensembleMean (u t)) - z) + (z - zClean)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖G (ensembleMean (u t)) - z‖ + ‖z - zClean‖ := norm_add_le _ _
    _ ≤ √(residualEnergy G z (u a)) + ‖z - zClean‖ := by gcongr

/-- **Noise stability of every member.** For every `t ∈ [a, b]` and every member,
`‖G u⁽ʲ⁾(t) - z†‖ ≤ √(J V(a)) + ‖z - z†‖`. -/
theorem noisy_member_residual_le (G : X →L[ℝ] Z) (z zClean : Z) {u : ℝ → Fin J → X} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (ekiField G z (u t)) t) {t : ℝ}
    (ht : t ∈ Icc a b) (j : Fin J) :
    ‖G (u t j) - zClean‖ ≤ √(J * residualEnergy G z (u a)) + ‖z - zClean‖ := by
  have hV := residualEnergy_antitoneOn G z hu ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have h1 : ‖G (u t j) - z‖ ≤ √(J * residualEnergy G z (u a)) := by
    have := Real.abs_le_sqrt ((norm_member_residual_sq_le G z (u t) j).trans
      (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg J)))
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  calc ‖G (u t j) - zClean‖ = ‖(G (u t j) - z) + (z - zClean)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖G (u t j) - z‖ + ‖z - zClean‖ := norm_add_le _ _
    _ ≤ √(J * residualEnergy G z (u a)) + ‖z - zClean‖ := by gcongr

end Noise

/-! ### Local existence -/

/-- The continuous-time EKI field is `C¹` (indeed polynomial) on the ensemble space. -/
theorem contDiff_ekiField (G : X →L[ℝ] Z) (z : Z) : ContDiff ℝ 1 (ekiField (J := J) G z) := by
  refine contDiff_pi.2 fun j ↦ ?_
  unfold ekiField coeff dev ensembleMean
  refine ContDiff.const_smul _ (ContDiff.sum fun k _ ↦ ContDiff.smul ?_ (by fun_prop))
  exact ContDiff.inner ℝ (by fun_prop) (by fun_prop)

/-- **Local existence (Picard–Lindelöf).** For every initial ensemble `u₀` and initial time
`t₀`, the continuous-time EKI flow has a solution on an open interval around `t₀`. -/
theorem exists_local_flow [CompleteSpace X] (G : X →L[ℝ] Z) (z : Z) (u₀ : Fin J → X) (t₀ : ℝ) :
    ∃ u : ℝ → Fin J → X, u t₀ = u₀ ∧ ∃ ε > (0 : ℝ),
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt u (ekiField G z (u t)) t :=
  ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
    (contDiff_ekiField G z).contDiffAt t₀

end MathlibExt.Analysis.Scattering.EnsembleKalmanInversionTomographyND
