/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

/-!
# Patching single-box bounds into lens-cap coercivity (BR-11d-3)

`LensCapCarlemanInjectivity3D` (#1541) proves injectivity of the shell X-ray transform from the
hypothesis `LensCapCoercivity`: a lower bound for the weighted cap form `Q_h(F)` on one lens cap.
The planned route to that hypothesis for a curved metric proves bounds on boxes of size `M √h` and
sums them. This file does the summing.

## Main results

* `rho`, `sum_rho_sq`, `sum_rho_sq_le`: the smooth profile
  `ρ(t) = sin(π/2 · s(t+1)) cos(π/2 · s(t))`, `s` = `Real.smoothTransition`, vanishes for `|t| ≥ 1`,
  and its integer shifts satisfy
  `∑ₖ ρ(t - k)² = 1` (for `|t| ≤ N - 1`, over `|k| ≤ N`) and `≤ 1` over any finite set.
* `gridChi`, `sum_gridChi_sq_of`, `sum_gridChi_sq_le`, `hasFDerivAt_gridChi`,
  `sum_norm_gridChiD_sq_le`: the `C^∞` grid partition `χ_k(x) = ∏ᵢ ρ(xᵢ / σ - kᵢ)` of the cube
  `[-N, N]³`. It has `∑ χ_k² = 1` on the cube of side `2σ(N - 1)`, `∑ χ_k² ≤ 1` everywhere, and
  `∑ₖ ‖∇χ_k‖² ≤ 27 C² / σ²`, where `C` bounds `|ρ'|`.
* `sum_sq_sub_le_of_grad`: for any finite family, `∑ⱼ ‖χⱼ'‖² ≤ G²` gives
  `∑ⱼ (χⱼ x - χⱼ y)² ≤ G² ‖x - y‖²`. This is the Lipschitz hypothesis of #1581.
* `chordIntegral_rep`, `chord_patch`: under #1541's metric bounds the chord integral is the integral
  over one chord for every integrand, so along a chord
  `∑ⱼ χⱼ(z) ∫ χⱼ F = ∫ F - ½ ∫ (∑ⱼ (χⱼ(z) - χⱼ)²) F`.
* `capDefect`, `sum_capForm_eq`: the exact patching identity `∑ⱼ Q(χⱼ F) = Q(F) - ½ D(F)`, where
  `D` is the cap form with `F(y)` replaced by `(∑ⱼ (χⱼ(z) - χⱼ(y))²) F(y)`. It is pointwise along
  each chord. It needs no kernel form of `Q` and no no-return condition, so it holds also for boxes
  that touch the outer sphere.
* `lensCapCoercivity_of_boxes` (headline): single-box bounds `c N(χⱼ F) ≤ h⁻³ Q(χⱼ F)`, a defect
  bound `h⁻³ |D(F)| ≤ ε N(F)`, a summing bound `N(F) ≤ Cov ∑ⱼ N(χⱼ F)` with `ε ≤ c / Cov`, and a
  duality bound `c_d hᵏ (∫ e^{D/h} F φ)² ≤ ‖φ‖²_{H¹} N(F)` give `LensCapCoercivity`, with constant
  `c_d c / (2 Cov)` and loss `h^{k+3}`.

## How the constants fit

The intended `N` lives in one global chart, #1589's cap chart
`ζ = (p₀ / √h, p₁ / √h, (‖p‖² - c²) / (2h))` with `p = O₀ (z + d x₀)` for a single frame `O₀`.
Its last coordinate is exactly `capDepth / h` on the whole cap. `N_h(F)` is the `H^{-1/2}_λ` form
`∫ ‖𝓕 u‖² / √(λ + π²‖ξ‖²)` of `u = e^{ζ₂} F` written in `ζ`. Each box bound must be stated in this
chart, with the frozen model written in the box's frame. On a lens cap with `d ≥ d₀ > 0` the cap
lies within angle `O(√((1 + d) η / (d r)))` of `x₀`, so those frames are uniformly bounded linear
maps. Bounds in a frame or scaling of each box's own do not patch: comparing their norms costs
powers of `h`.

The partition is the grid `gridChi` of side-`M` cubes in `ζ`, composed with the chart. Its
gradient bound is `O(1/M)` in `ζ`, uniformly in `h`, so the summing constant stays bounded. The
defect should be `O(1/M²)`. Even the flat kernel is not translation-invariant in the global chart,
since the chart's frame varies with `ζ`. So #1581 (`BoxCommutatorTranslationKernel3D`) covers only
the frozen part of each box, and the rest needs a curved-minus-frozen bound weighted by
`(Δχ)²`. So `ε ≤ c / Cov` holds once `M` is large. #1581's constants grow like `√λ`, so `M` has
to grow like `λ^{1/4}`. All of this concerns the hypotheses only: the theorems here are stated for
an abstract `N` and an abstract partition.

## What is not proved

* The single-box bound, the defect bound, the summing bound and the duality bound are hypotheses.
  `N` is an abstract functional.
* The integrability needed to exchange the box sum with the two integrals of the cap form is a
  hypothesis (`PatchIntegrable`). `chordIntegral` is defined by choice, and its measurability in the
  launch is not proved anywhere.
* The partition is not adapted to the cap. It is the grid on a cube containing it, which is enough
  since only `∑ χ² = 1` on the cap and `≤ 1` elsewhere are used.

## References

No mathematical novelty is claimed. The patching of localized estimates with a quadratic partition
of unity and a double-commutator defect is standard; see A. Vasy, *A semiclassical approach to
geometric X-ray transforms in the presence of convexity*, arXiv:2012.14307, and G. Uhlmann,
A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math. 205 (2016),
83–120.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Real
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D

/-! ## A smooth quadratic partition of unity on the line -/

/-- The one-dimensional profile: `ρ(t) = sin(π/2 · s(t+1)) · cos(π/2 · s(t))`. -/
def rho (t : ℝ) : ℝ := sin (π / 2 * smoothTransition (t + 1)) * cos (π / 2 * smoothTransition t)

theorem contDiff_rho : ContDiff ℝ ∞ rho := by
  unfold rho
  exact ((contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const))).sin).mul
    ((contDiff_const.mul smoothTransition.contDiff).cos)

theorem rho_of_le {t : ℝ} (ht : t ≤ -1) : rho t = 0 := by
  simp [rho, smoothTransition.zero_of_nonpos (by linarith : t + 1 ≤ 0)]

theorem rho_of_ge {t : ℝ} (ht : 1 ≤ t) : rho t = 0 := by
  simp [rho, smoothTransition.one_of_one_le ht]

theorem rho_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : rho t = 0 := by
  rcases le_abs'.1 ht with h | h
  · exact rho_of_le h
  · exact rho_of_ge h

theorem rho_sq_add {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : rho t ^ 2 + rho (t - 1) ^ 2 = 1 := by
  have e1 : smoothTransition (t + 1) = 1 := smoothTransition.one_of_one_le (by linarith)
  have e2 : smoothTransition (t - 1) = 0 := smoothTransition.zero_of_nonpos (by linarith)
  simp only [rho, e1, sub_add_cancel, e2, mul_one, mul_zero, cos_zero, sin_pi_div_two, one_mul]
  exact cos_sq_add_sin_sq _

/-- On `|t| ≤ N - 1` the squares of the shifts `ρ(t - k)`, `|k| ≤ N`, sum to `1`. -/
theorem sum_rho_sq {N : ℤ} {t : ℝ} (ht : |t| ≤ N - 1) :
    ∑ k ∈ Finset.Icc (-N) N, rho (t - k) ^ 2 = 1 := by
  set n := ⌊t⌋ with hn
  have hf : (n : ℝ) ≤ t := Int.floor_le t
  have hf' : t < n + 1 := Int.lt_floor_add_one t
  have hab := abs_le.1 ht
  have hnN : -N ≤ n := by
    have : ((-N : ℤ) : ℝ) < n + 1 := by push_cast; linarith
    exact_mod_cast (Int.lt_add_one_iff.1 (by exact_mod_cast this))
  have hnN' : n + 1 ≤ N := by
    have : (n : ℝ) < N := by linarith
    exact_mod_cast (Int.add_one_le_iff.2 (by exact_mod_cast this))
  rw [Finset.sum_eq_add_of_mem n (n + 1) (Finset.mem_Icc.2 ⟨hnN, by omega⟩)
    (Finset.mem_Icc.2 ⟨by omega, hnN'⟩) (by omega)]
  · push_cast
    have := rho_sq_add (t := t - n) (by linarith) (by linarith)
    rw [show t - (n + 1 : ℝ) = t - n - 1 by ring]; exact this
  · intro k _ hk
    rw [rho_eq_zero, zero_pow two_ne_zero]
    rcases lt_or_gt_of_ne hk.1 with h | h
    · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Int.add_one_le_iff.2 h)
      rw [abs_of_pos (by linarith)]; linarith
    · have : (n : ℝ) + 2 ≤ k := by
        have : n + 1 < k := lt_of_le_of_ne (by omega) (Ne.symm hk.2)
        exact_mod_cast (by omega : n + 2 ≤ k)
      rw [abs_of_neg (by linarith)]; linarith

/-- Any finite sum of the squares of shifts is at most `1`. -/
theorem sum_rho_sq_le (s : Finset ℤ) (t : ℝ) : ∑ k ∈ s, rho (t - k) ^ 2 ≤ 1 := by
  set n := ⌊t⌋
  have hf : (n : ℝ) ≤ t := Int.floor_le t
  have hf' : t < n + 1 := Int.lt_floor_add_one t
  have hz : ∀ k ∈ s, k ∉ ({n, n + 1} : Finset ℤ) → rho (t - k) ^ 2 = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [rho_eq_zero, zero_pow two_ne_zero]
    rcases lt_or_gt_of_ne hk.1 with h | h
    · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Int.add_one_le_iff.2 h)
      rw [abs_of_pos (by linarith)]; linarith
    · have : (n : ℝ) + 2 ≤ k := by
        have : n + 1 < k := lt_of_le_of_ne (by omega) (Ne.symm hk.2)
        exact_mod_cast (by omega : n + 2 ≤ k)
      rw [abs_of_neg (by linarith)]; linarith
  calc ∑ k ∈ s, rho (t - k) ^ 2 ≤ ∑ k ∈ ({n, n + 1} : Finset ℤ), rho (t - k) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not s (· ∈ ({n, n + 1} : Finset ℤ))]
        rw [Finset.sum_eq_zero (s := s.filter _) (fun k hk => hz k (Finset.mem_filter.1 hk).1
          (Finset.mem_filter.1 hk).2), add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.1 hk).2)
          (fun _ _ _ => sq_nonneg _)
    _ = 1 := by
        rw [Finset.sum_pair (by omega)]; push_cast
        have := rho_sq_add (t := t - n) (by linarith) (by linarith)
        rw [show t - (n + 1 : ℝ) = t - n - 1 by ring]; exact this


/-- A function vanishing off `[-1, 1]` and bounded by `C` has at most three nonzero integer shifts
at each point. -/
theorem sum_sq_shift_le {g : ℝ → ℝ} {C : ℝ} (hg : ∀ s, 1 < |s| → g s = 0) (hC : ∀ s, |g s| ≤ C)
    (s : Finset ℤ) (t : ℝ) : ∑ k ∈ s, g (t - k) ^ 2 ≤ 3 * C ^ 2 := by
  set n := ⌊t⌋
  have hf : (n : ℝ) ≤ t := Int.floor_le t
  have hf' : t < n + 1 := Int.lt_floor_add_one t
  set T : Finset ℤ := {n - 1, n, n + 1}
  have hz : ∀ k ∈ s, k ∉ T → g (t - k) ^ 2 = 0 := by
    intro k _ hk
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hg, zero_pow two_ne_zero]
    rcases lt_or_gt_of_ne hk.1 with h | h
    · have : (k : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : k + 2 ≤ n)
      rw [abs_of_pos (by linarith)]; linarith
    · have : (n : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : n + 2 ≤ k)
      rw [abs_of_neg (by linarith)]; linarith
  have hC0 : ∀ u, g u ^ 2 ≤ C ^ 2 := fun u => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC u) 2
  calc ∑ k ∈ s, g (t - k) ^ 2 ≤ ∑ k ∈ T, g (t - k) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not s (· ∈ T)]
        rw [Finset.sum_eq_zero (s := s.filter _) (fun k hk => hz k (Finset.mem_filter.1 hk).1
          (Finset.mem_filter.1 hk).2), add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.1 hk).2)
          (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ _k ∈ T, C ^ 2 := Finset.sum_le_sum fun k _ => hC0 _
    _ ≤ 3 * C ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (T.card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
        nlinarith [sq_nonneg C]

theorem deriv_rho_eq_zero {s : ℝ} (hs : 1 < |s|) : deriv rho s = 0 := by
  rcases lt_abs.1 hs with h | h
  · have : rho =ᶠ[nhds s] fun _ => 0 :=
      (eventually_gt_nhds h).mono fun u hu => rho_of_ge hu.le
    rw [this.deriv_eq, deriv_const]
  · have : rho =ᶠ[nhds s] fun _ => 0 :=
      (eventually_lt_nhds (by linarith : s < -1)).mono fun u hu => rho_of_le hu.le
    rw [this.deriv_eq, deriv_const]

theorem continuous_deriv_rho : Continuous (deriv rho) :=
  contDiff_rho.continuous_deriv (by simp)

theorem exists_deriv_rho_bound : ∃ C, 0 ≤ C ∧ ∀ s, |deriv rho s| ≤ C := by
  have hcs : HasCompactSupport (deriv rho) := by
    refine HasCompactSupport.intro (K := Set.Icc (-1) 1) isCompact_Icc fun s hs => ?_
    refine deriv_rho_eq_zero ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at hs
    rcases hs with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact h
  obtain ⟨C, hC⟩ := continuous_deriv_rho.bounded_above_of_compact_support hcs
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun s => by simpa using hC s⟩


/-- The cells of the grid: `k ∈ ([-N, N] ∩ ℤ)³`. -/
abbrev Cell (N : ℤ) : Type := Fin 3 → (Finset.Icc (-N) N : Finset ℤ)

/-- The grid partition at scale `σ`: `χ_k(x) = ∏ᵢ ρ(xᵢ / σ - kᵢ)`. -/
def gridChi (σ : ℝ) (N : ℤ) (k : Cell N) (x : E3) : ℝ := ∏ i, rho (x i / σ - (k i : ℤ))

theorem sum_gridChi_sq_eq (σ : ℝ) (N : ℤ) (x : E3) :
    ∑ k : Cell N, gridChi σ N k x ^ 2 =
      ∏ i : Fin 3, ∑ m ∈ Finset.Icc (-N) N, rho (x i / σ - m) ^ 2 := by
  simp only [gridChi, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (m : (Finset.Icc (-N) N : Finset ℤ)) =>
    rho (x i / σ - (m : ℤ)) ^ 2)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Finset.sum_coe_sort (Finset.Icc (-N) N) fun m => rho (x i / σ - m) ^ 2

theorem sum_gridChi_sq_le (σ : ℝ) (N : ℤ) (x : E3) : ∑ k : Cell N, gridChi σ N k x ^ 2 ≤ 1 := by
  rw [sum_gridChi_sq_eq]
  exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    fun i _ => sum_rho_sq_le _ _

theorem sum_gridChi_sq_of {σ : ℝ} {N : ℤ} {x : E3} (hx : ∀ i, |x i / σ| ≤ N - 1) :
    ∑ k : Cell N, gridChi σ N k x ^ 2 = 1 := by
  rw [sum_gridChi_sq_eq]
  exact Finset.prod_eq_one fun i _ => sum_rho_sq (hx i)


/-- The derivative of one factor `x ↦ ρ(xᵢ / σ - m)`. -/
def facD (σ : ℝ) (i : Fin 3) (m : ℤ) (x : E3) : E3 →L[ℝ] ℝ :=
  (deriv rho (x i / σ - m) / σ) • EuclideanSpace.proj (𝕜 := ℝ) i

theorem hasFDerivAt_fac (σ : ℝ) (i : Fin 3) (m : ℤ) (x : E3) :
    HasFDerivAt (fun y : E3 => rho (y i / σ - m)) (facD σ i m x) x := by
  have h1 : HasFDerivAt (fun y : E3 => y i / σ - m)
      ((1 / σ) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt (x := x)).const_smul (1 / σ)
    refine (this.sub_const (m : ℝ)).congr_fderiv rfl |>.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y => by simp [div_eq_inv_mul]
  have h2 := ((contDiff_rho.differentiable (by simp)) (x i / σ - m)).hasDerivAt
  refine (h2.comp_hasFDerivAt x h1).congr_fderiv ?_
  rw [facD, smul_smul, one_div]; simp only [div_eq_mul_inv]

theorem norm_facD_le (σ : ℝ) (hσ : 0 < σ) (i : Fin 3) (m : ℤ) (x : E3) :
    ‖facD σ i m x‖ ≤ |deriv rho (x i / σ - m)| / σ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [facD, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
    norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos hσ]
  have := PiLp.norm_apply_le v i
  rw [Real.norm_eq_abs] at this
  rw [mul_comm (|_| / σ) ‖v‖]
  calc |deriv rho (x i / σ - m)| / σ * |v i| ≤ |deriv rho (x i / σ - m)| / σ * ‖v‖ :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = ‖v‖ * (|deriv rho (x i / σ - m)| / σ) := by ring

/-- The derivative of `χ_k`. -/
def gridChiD (σ : ℝ) (N : ℤ) (k : Cell N) (x : E3) : E3 →L[ℝ] ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, rho (x j / σ - (k j : ℤ))) • facD σ i (k i) x

theorem hasFDerivAt_gridChi (σ : ℝ) (N : ℤ) (k : Cell N) (x : E3) :
    HasFDerivAt (gridChi σ N k) (gridChiD σ N k x) x := by
  have := HasFDerivAt.finsetProd (u := Finset.univ) (x := x)
    (g := fun i (y : E3) => rho (y i / σ - (k i : ℤ))) (g' := fun i => facD σ i (k i) x)
    fun i _ => hasFDerivAt_fac σ i (k i) x
  exact this


/-- The factor profile of the squared derivative in direction `i`. -/
def hProf (σ : ℝ) (x : E3) (i j : Fin 3) (m : ℤ) : ℝ :=
  if j = i then (deriv rho (x j / σ - m) / σ) ^ 2 else rho (x j / σ - m) ^ 2

theorem sq_term_eq (σ : ℝ) (N : ℤ) (k : Cell N) (x : E3) (i : Fin 3) :
    ((∏ j ∈ Finset.univ.erase i, rho (x j / σ - (k j : ℤ))) * (deriv rho (x i / σ - (k i : ℤ)) / σ))
      ^ 2 = ∏ j, hProf σ x i j (k j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => hProf σ x i j (k j)) (Finset.mem_univ i)]
  rw [mul_pow, mul_comm, ← Finset.prod_pow]
  congr 1
  · simp [hProf]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [hProf, Finset.ne_of_mem_erase hj]

theorem sum_prod_hProf_le {σ : ℝ} (hσ : 0 < σ) {C : ℝ} (hC : ∀ s, |deriv rho s| ≤ C)
    (N : ℤ) (x : E3) (i : Fin 3) :
    ∑ k : Cell N, ∏ j, hProf σ x i j (k j) ≤ 3 * C ^ 2 / σ ^ 2 := by
  rw [← Fintype.prod_sum (fun (j : Fin 3) (m : (Finset.Icc (-N) N : Finset ℤ)) =>
    hProf σ x i j (m : ℤ))]
  have hs : ∀ j, ∑ m : (Finset.Icc (-N) N : Finset ℤ), hProf σ x i j (m : ℤ) =
      ∑ m ∈ Finset.Icc (-N) N, hProf σ x i j m := fun j =>
    Finset.sum_coe_sort (Finset.Icc (-N) N) fun m => hProf σ x i j m
  simp only [hs]
  have hb : ∀ j ∈ Finset.univ, ∑ m ∈ Finset.Icc (-N) N, hProf σ x i j m ≤
      if j = i then 3 * C ^ 2 / σ ^ 2 else 1 := by
    intro j _
    by_cases hji : j = i
    · simp only [hProf, hji, ite_true]
      have := sum_sq_shift_le (g := fun s => deriv rho s / σ) (C := C / σ)
        (fun s hs => by simp [deriv_rho_eq_zero hs])
        (fun s => by rw [abs_div, abs_of_pos hσ]; exact div_le_div_of_nonneg_right (hC s) hσ.le)
        (Finset.Icc (-N) N) (x i / σ)
      simpa [div_pow, mul_div_assoc] using this
    · simp only [hProf, hji, ite_false]; exact sum_rho_sq_le _ _
  calc ∏ j, ∑ m ∈ Finset.Icc (-N) N, hProf σ x i j m
      ≤ ∏ j, (if j = i then 3 * C ^ 2 / σ ^ 2 else 1) :=
        Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun m _ => by
          change 0 ≤ hProf σ x i j m
          unfold hProf; split_ifs <;> positivity) hb
    _ = 3 * C ^ 2 / σ ^ 2 := by simp

/-- **The gradient bound**: `∑ₖ ‖∇χₖ(x)‖² ≤ 27 C² / σ²`, where `C` bounds `|ρ'|`. -/
theorem sum_norm_gridChiD_sq_le {σ : ℝ} (hσ : 0 < σ) {C : ℝ} (hC : ∀ s, |deriv rho s| ≤ C)
    (N : ℤ) (x : E3) : ∑ k : Cell N, ‖gridChiD σ N k x‖ ^ 2 ≤ 27 * C ^ 2 / σ ^ 2 := by
  have hk : ∀ k : Cell N, ‖gridChiD σ N k x‖ ^ 2 ≤ 3 * ∑ i, ∏ j, hProf σ x i j (k j) := by
    intro k
    have h1 : ‖gridChiD σ N k x‖ ≤ ∑ i, |(∏ j ∈ Finset.univ.erase i, rho (x j / σ - (k j : ℤ))) *
        (deriv rho (x i / σ - (k i : ℤ)) / σ)| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hσ]
      exact mul_le_mul_of_nonneg_left (norm_facD_le σ hσ i _ x) (abs_nonneg _)
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 3 =>
      |(∏ j ∈ Finset.univ.erase i, rho (x j / σ - (k j : ℤ))) *
        (deriv rho (x i / σ - (k i : ℤ)) / σ)|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs, Nat.cast_ofNat] at h2
    calc ‖gridChiD σ N k x‖ ^ 2 ≤ (∑ i, |(∏ j ∈ Finset.univ.erase i, rho (x j / σ - (k j : ℤ))) *
          (deriv rho (x i / σ - (k i : ℤ)) / σ)|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ = 3 * ∑ i, ∏ j, hProf σ x i j (k j) := by simp only [sq_term_eq]
  calc ∑ k : Cell N, ‖gridChiD σ N k x‖ ^ 2 ≤ ∑ k : Cell N, 3 * ∑ i, ∏ j, hProf σ x i j (k j) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = 3 * ∑ i, ∑ k : Cell N, ∏ j, hProf σ x i j (k j) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 3 * ∑ _i : Fin 3, 3 * C ^ 2 / σ ^ 2 := by
        gcongr with i; exact sum_prod_hProf_le hσ hC N x i
    _ = 27 * C ^ 2 / σ ^ 2 := by simp; ring


/-- **Gradient bound gives the Lipschitz bound of the family**: if `∑ⱼ ‖χⱼ'(x)‖² ≤ G²`
everywhere, then `∑ⱼ (χⱼ x - χⱼ y)² ≤ G² ‖x - y‖²`. -/
theorem sum_sq_sub_le_of_grad {ι : Type*} [Fintype ι] {χ : ι → E3 → ℝ}
    {χ' : ι → E3 → (E3 →L[ℝ] ℝ)} {G : ℝ} (hG0 : 0 ≤ G)
    (hd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x) (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2)
    (x y : E3) : ∑ j, (χ j x - χ j y) ^ 2 ≤ G ^ 2 * ‖x - y‖ ^ 2 := by
  let e := (EuclideanSpace.equiv ι ℝ).symm
  let Φ : E3 → EuclideanSpace ℝ ι := fun z => e fun j => χ j z
  let Φ' : E3 → E3 →L[ℝ] EuclideanSpace ℝ ι := fun z =>
    (e : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).comp (ContinuousLinearMap.pi fun j => χ' j z)
  have hΦ : ∀ z, HasFDerivAt Φ (Φ' z) z := fun z =>
    (e : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt.comp z
      (hasFDerivAt_pi.2 fun j => hd j z)
  have hb : ∀ z, ‖Φ' z‖ ≤ G := by
    intro z
    refine ContinuousLinearMap.opNorm_le_bound _ hG0 fun v => ?_
    have hn : ‖Φ' z v‖ ^ 2 = ∑ j, (χ' j z v) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [Φ', e]
    have h2 : ‖Φ' z v‖ ^ 2 ≤ (G * ‖v‖) ^ 2 := by
      rw [hn, mul_pow]
      calc ∑ j, (χ' j z v) ^ 2 ≤ ∑ j, ‖χ' j z‖ ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [← mul_pow, ← sq_abs, ← Real.norm_eq_abs]
            exact pow_le_pow_left₀ (norm_nonneg _) ((χ' j z).le_opNorm v) 2
        _ = (∑ j, ‖χ' j z‖ ^ 2) * ‖v‖ ^ 2 := by rw [Finset.sum_mul]
        _ ≤ G ^ 2 * ‖v‖ ^ 2 := by gcongr; exact hG z
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hΦ z).hasFDerivWithinAt) (fun z _ => hb z) (Set.mem_univ y) (Set.mem_univ x)
  have hn : ‖Φ x - Φ y‖ ^ 2 = ∑ j, (χ j x - χ j y) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Φ, e]
  rw [← hn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hmv 2


/-! ## The patching identity for the cap form -/


variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K : ℝ}

/-- Under the standing metric bounds, the chord integral at `(z, v)` is either the integral over one
fixed chord, for every integrand, or `0` for every integrand. -/
theorem chordIntegral_rep (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) (z v : E3) :
    (∃ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < 0 ∧ 0 < b ∧ ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b ∧
      ∀ G : E3 → ℝ, chordIntegral g Dg r₀ R G z v = ∫ t in a..b, G (γ t)) ∨
    ∀ G : E3 → ℝ, chordIntegral g Dg r₀ R G z v = 0 := by
  by_cases hex : ∃ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < 0 ∧ 0 < b ∧
      ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b ∧ γ 0 = z ∧ γ' 0 = v ∧ ‖γ a‖ = R ∧ ‖γ b‖ = R
  · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h1, hγa, hγb⟩ := hex
    refine Or.inl ⟨γ, γ', γ'', a, b, ha, hb, hγ, fun G => ?_⟩
    rw [← h0, ← h1]
    exact chordIntegral_eq hR hc₀ hC hM hK0 hconv hg hK hγ ha hb hγa hγb
  · refine Or.inr fun G => ?_
    rw [chordIntegral, dite_eq_right]
    rintro ⟨I, γ, γ', γ'', a, b, ha, hb, hγ, h0, h1, hγa, hγb, _⟩
    exact hex ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h1, hγa, hγb⟩

theorem intervalIntegrable_comp {γ γ' γ'' : ℝ → E3} {a b : ℝ} (hab : a < b)
    (hγ : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {G : E3 → ℝ} (hG : Measurable G) {B : ℝ}
    (hB : ∀ y, |G y| ≤ B) : IntervalIntegrable (fun t => G (γ t)) volume a b := by
  have hc : ContinuousOn γ (Icc a b) := fun t ht => (hγ.hasDeriv_γ t ht).continuousWithinAt
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  refine Integrable.of_bound (C := B)
    (hG.comp_aemeasurable (hc.aemeasurable measurableSet_Icc)).aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using hB (γ t))

/-- The algebra: with `∑ aⱼ² = 1` and `∑ bⱼ² = 1` where `f ≠ 0`,
`∑ aⱼ (bⱼ f) = f - ½ ∑ (aⱼ - bⱼ)² f`. -/
theorem sum_mul_eq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (f : ℝ) (ha : ∑ j ∈ s, a j ^ 2 = 1)
    (hb : f ≠ 0 → ∑ j ∈ s, b j ^ 2 = 1) :
    ∑ j ∈ s, a j * (b j * f) = f - 1 / 2 * ((∑ j ∈ s, (a j - b j) ^ 2) * f) := by
  by_cases hf : f = 0
  · simp [hf]
  have e : ∑ j ∈ s, (a j - b j) ^ 2 =
      ∑ j ∈ s, a j ^ 2 + ∑ j ∈ s, b j ^ 2 - 2 * ∑ j ∈ s, a j * b j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, ha, hb hf]
  have : ∑ j ∈ s, a j * (b j * f) = (∑ j ∈ s, a j * b j) * f := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring


/-- **The chord identity**: along one chord, `∑ⱼ χⱼ(z) ∫ χⱼ F = ∫ F - ½ ∫ (∑ⱼ (χⱼ(z) - χⱼ)²) F`. -/
theorem chord_patch (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) {ι : Type*} (s : Finset ι) {χ : ι → E3 → ℝ}
    (hχm : ∀ j, Measurable (χ j)) (hχ1 : ∀ x, ∑ j ∈ s, χ j x ^ 2 ≤ 1) {F : E3 → ℝ}
    (hFm : Measurable F) {m : ℝ} (hFb : ∀ y, |F y| ≤ m)
    (hF1 : ∀ y, F y ≠ 0 → ∑ j ∈ s, χ j y ^ 2 = 1)
    (z v : E3) (hz : ∑ j ∈ s, χ j z ^ 2 = 1) :
    ∑ j ∈ s, χ j z * chordIntegral g Dg r₀ R (fun y => χ j y * F y) z v =
      chordIntegral g Dg r₀ R F z v - 1 / 2 *
        chordIntegral g Dg r₀ R (fun y => (∑ j ∈ s, (χ j z - χ j y) ^ 2) * F y) z v := by
  have hχb : ∀ j ∈ s, ∀ x, |χ j x| ≤ 1 := fun j hj x => by
    have h := (Finset.single_le_sum (f := fun j => χ j x ^ 2) (fun _ _ => sq_nonneg _) hj).trans
      (hχ1 x)
    exact (sq_le_one_iff_abs_le_one _).1 h
  rcases chordIntegral_rep hR hc₀ hC hM hK0 hconv hg hK z v with
    ⟨γ, γ', γ'', a, b, ha, hb, hγ, hrep⟩ | h0
  · simp only [hrep]
    have hab : a < b := ha.trans hb
    have hm0 : 0 ≤ m := (abs_nonneg _).trans (hFb 0)
    have hiF : IntervalIntegrable (fun t => F (γ t)) volume a b :=
      intervalIntegrable_comp hab hγ hFm hFb
    have hij : ∀ j ∈ s, IntervalIntegrable (fun t => χ j (γ t) * F (γ t)) volume a b :=
      fun j hj => intervalIntegrable_comp (G := fun y => χ j y * F y) hab hγ
        ((hχm j).mul hFm) (B := 1 * m) fun y => by
          rw [abs_mul]; exact mul_le_mul (hχb j hj y) (hFb y) (abs_nonneg _) zero_le_one
    have hD : IntervalIntegrable
        (fun t => (∑ j ∈ s, (χ j z - χ j (γ t)) ^ 2) * F (γ t)) volume a b := by
      refine intervalIntegrable_comp (G := fun y => (∑ j ∈ s, (χ j z - χ j y) ^ 2) * F y) hab hγ
        ((Finset.measurable_sum _ fun j _ => (measurable_const.sub (hχm j)).pow_const 2).mul hFm)
        (B := 4 * m) fun y => ?_
      have hs : ∑ j ∈ s, (χ j z - χ j y) ^ 2 ≤ 4 := by
        calc ∑ j ∈ s, (χ j z - χ j y) ^ 2 ≤ ∑ j ∈ s, (2 * χ j z ^ 2 + 2 * χ j y ^ 2) :=
              Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (χ j z + χ j y)]
          _ = 2 * ∑ j ∈ s, χ j z ^ 2 + 2 * ∑ j ∈ s, χ j y ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ ≤ 4 := by linarith [hχ1 z, hχ1 y]
      rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact mul_le_mul hs (hFb y) (abs_nonneg _) (by norm_num)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hiF (hD.const_mul _)]
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun j hj => (hij j hj).const_mul _]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact sum_mul_eq s (fun j => χ j z) (fun j => χ j (γ t)) (F (γ t)) hz (hF1 (γ t))
  · simp [h0]


variable {x₀ : E3} {d r η : ℝ}

/-- The inner launch integral `∫_w W_h(z, w) I(G; z, launch w)`. -/
def launchInt (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (W : ℝ → E3 → Dir → ℝ)
    (h : ℝ) (G : E3 → ℝ) (z : E3) : ℝ :=
  ∫ w : Dir, W h z w * chordIntegral g Dg r₀ R G z (launch g z w) ∂(volume : Measure E3).toSphere

/-- **The box defect of the cap form**: the cap form with `F(y)` replaced on each chord by
`(∑ⱼ (χⱼ(z) - χⱼ(y))²) F(y)`. -/
def capDefect (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (x₀ : E3) (d r η : ℝ)
    (W : ℝ → E3 → Dir → ℝ) (h : ℝ) {ι : Type*} (s : Finset ι) (χ : ι → E3 → ℝ)
    (F : E3 → ℝ) : ℝ :=
  ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) * F z *
    launchInt g Dg r₀ R W h (fun y => (∑ j ∈ s, (χ j z - χ j y) ^ 2) * F y) z

theorem capForm_eq_launchInt (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (F : E3 → ℝ) :
    capForm g Dg r₀ R x₀ d r η W h F =
      ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) * F z * launchInt g Dg r₀ R W h F z := rfl

/-- Integrability needed to exchange the box sum with the two integrals of the cap form. -/
structure PatchIntegrable (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (x₀ : E3)
    (d r η : ℝ) (W : ℝ → E3 → Dir → ℝ) (h : ℝ) {ι : Type*} (s : Finset ι) (χ : ι → E3 → ℝ)
    (F : E3 → ℝ) : Prop where
  inner_box : ∀ z, F z ≠ 0 → ∀ j ∈ s, Integrable
    (fun w : Dir => W h z w * chordIntegral g Dg r₀ R (fun y => χ j y * F y) z (launch g z w))
    (volume : Measure E3).toSphere
  inner_one : ∀ z, F z ≠ 0 → Integrable
    (fun w : Dir => W h z w * chordIntegral g Dg r₀ R F z (launch g z w))
    (volume : Measure E3).toSphere
  inner_defect : ∀ z, F z ≠ 0 → Integrable (fun w : Dir => W h z w *
      chordIntegral g Dg r₀ R (fun y => (∑ j ∈ s, (χ j z - χ j y) ^ 2) * F y) z (launch g z w))
    (volume : Measure E3).toSphere
  outer_box : ∀ j ∈ s, Integrable fun z => Real.exp (2 * capDepth x₀ d r η z / h) *
    (χ j z * F z) * launchInt g Dg r₀ R W h (fun y => χ j y * F y) z
  outer_one : Integrable fun z => Real.exp (2 * capDepth x₀ d r η z / h) * F z *
    launchInt g Dg r₀ R W h F z
  outer_defect : Integrable fun z => Real.exp (2 * capDepth x₀ d r η z / h) * F z *
    launchInt g Dg r₀ R W h (fun y => (∑ j ∈ s, (χ j z - χ j y) ^ 2) * F y) z

/-- **The patching identity**: `∑ⱼ Q(χⱼ F) = Q(F) - ½ D(F)`, exactly. -/
theorem sum_capForm_eq (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) {ι : Type*} (s : Finset ι) {χ : ι → E3 → ℝ}
    (hχm : ∀ j, Measurable (χ j)) (hχ1 : ∀ x, ∑ j ∈ s, χ j x ^ 2 ≤ 1) {F : E3 → ℝ}
    (hFm : Measurable F) {m : ℝ} (hFb : ∀ y, |F y| ≤ m)
    (hF1 : ∀ y, F y ≠ 0 → ∑ j ∈ s, χ j y ^ 2 = 1)
    (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (hI : PatchIntegrable g Dg r₀ R x₀ d r η W h s χ F) :
    ∑ j ∈ s, capForm g Dg r₀ R x₀ d r η W h (fun y => χ j y * F y) =
      capForm g Dg r₀ R x₀ d r η W h F - 1 / 2 * capDefect g Dg r₀ R x₀ d r η W h s χ F := by
  set E : E3 → ℝ := fun z => Real.exp (2 * capDepth x₀ d r η z / h)
  have hz : ∀ z, F z ≠ 0 → ∑ j ∈ s, χ j z * launchInt g Dg r₀ R W h (fun y => χ j y * F y) z =
      launchInt g Dg r₀ R W h F z - 1 / 2 *
        launchInt g Dg r₀ R W h (fun y => (∑ j ∈ s, (χ j z - χ j y) ^ 2) * F y) z := by
    intro z hFz
    unfold launchInt
    rw [← integral_const_mul, ← integral_sub (hI.inner_one z hFz)
      ((hI.inner_defect z hFz).const_mul _)]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun j hj => (hI.inner_box z hFz j hj).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have := chord_patch hR hc₀ hC hM hK0 hconv hg hK s hχm hχ1 hFm hFb hF1 z (launch g z w)
      (hF1 z hFz)
    simp only
    rw [show ∑ j ∈ s, χ j z * (W h z w * chordIntegral g Dg r₀ R (fun y => χ j y * F y) z
        (launch g z w)) = W h z w * ∑ j ∈ s, χ j z *
          chordIntegral g Dg r₀ R (fun y => χ j y * F y) z (launch g z w) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, this]
    ring
  simp only [capForm_eq_launchInt, capDefect]
  rw [← integral_finsetSum _ fun j hj => hI.outer_box j hj, ← integral_const_mul,
    ← integral_sub hI.outer_one (hI.outer_defect.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  by_cases hFz : F z = 0
  · simp [hFz]
  rw [show ∑ j ∈ s, Real.exp (2 * capDepth x₀ d r η z / h) * (χ j z * F z) *
      launchInt g Dg r₀ R W h (fun y => χ j y * F y) z =
      Real.exp (2 * capDepth x₀ d r η z / h) * F z *
        ∑ j ∈ s, χ j z * launchInt g Dg r₀ R W h (fun y => χ j y * F y) z by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hz z hFz]
  ring


theorem patch_absorb {Q S N D c Cov ε : ℝ} (hc : 0 < c) (hCov : 0 < Cov) (hN : 0 ≤ N)
    (hbox : c * S ≤ Q - 1 / 2 * D) (hD : |D| ≤ ε * N) (hsum : N ≤ Cov * S) (hε : ε ≤ c / Cov) :
    c / (2 * Cov) * N ≤ Q := by
  have h1 : c / Cov * N ≤ c * S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hCov]; nlinarith
  have h2 : ε * N ≤ c / Cov * N := mul_le_mul_of_nonneg_right hε hN
  have h3 : -D ≤ |D| := neg_le_abs D
  have : c / (2 * Cov) * N = c / Cov * N / 2 := by field_simp
  rw [this]; linarith

/-- A bounded measurable function supported in the cap. -/
def CapFn (x₀ : E3) (d r η : ℝ) (F : E3 → ℝ) : Prop :=
  Measurable F ∧ (∃ m, ∀ z, |F z| ≤ m) ∧ ∀ z ∉ lensCap x₀ d r η, F z = 0

/-- **`LensCapCoercivity` from boxes.** A partition `χ_h` of the cap (`∑ χ² ≤ 1`, `= 1` on the
cap), a functional `N` with the single-box bound `c N(χⱼ F) ≤ h⁻³ Q(χⱼ F)`, the defect bound
`h⁻³ |D(F)| ≤ ε N(F)`, the summing bound `N(F) ≤ Cov ∑ N(χⱼ F)` with `ε ≤ c / Cov`, and the
duality `c_d hᵏ (∫ e^{D/h} F φ)² ≤ ‖φ‖²_{H¹} N(F)` give `LensCapCoercivity` with loss `h^{k+3}`. -/
theorem lensCapCoercivity_of_boxes (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K)
    {S B h₀ : ℝ} {W : ℝ → E3 → Dir → ℝ} (hh₀ : 0 < h₀) (hWB : ∀ h z w, |W h z w| ≤ B)
    (hWS : ∀ h ∈ Ioo 0 h₀, ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h)
    {ι : Type*} (s : ℝ → Finset ι) (χ : ℝ → ι → E3 → ℝ) (hχm : ∀ h j, Measurable (χ h j))
    (hχ1 : ∀ h x, ∑ j ∈ s h, χ h j x ^ 2 ≤ 1)
    (hχcap : ∀ h, ∀ x ∈ lensCap x₀ d r η, ∑ j ∈ s h, χ h j x ^ 2 = 1)
    (N : ℝ → (E3 → ℝ) → ℝ) {c Cov ε cd : ℝ} {k : ℕ} (hc : 0 < c) (hCov : 0 < Cov) (hcd : 0 < cd)
    (hε : ε ≤ c / Cov)
    (hN0 : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F → 0 ≤ N h F)
    (hbox : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F → ∀ j ∈ s h,
      c * N h (fun y => χ h j y * F y) ≤
        (h ^ 3)⁻¹ * capForm g Dg r₀ R x₀ d r η W h (fun y => χ h j y * F y))
    (hdef : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
      (h ^ 3)⁻¹ * |capDefect g Dg r₀ R x₀ d r η W h (s h) (χ h) F| ≤ ε * N h F)
    (hsum : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
      N h F ≤ Cov * ∑ j ∈ s h, N h (fun y => χ h j y * F y))
    (hdual : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F → ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ →
        cd * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2 ≤
          ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) * N h F)
    (hint : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
      PatchIntegrable g Dg r₀ R x₀ d r η W h (s h) (χ h) F) :
    LensCapCoercivity g Dg r₀ R x₀ d r η := by
  refine ⟨S, B, h₀, cd * (c / (2 * Cov)), k + 3, W, hh₀, by positivity, hWB, hWS, ?_⟩
  intro h hh F hFm hFb hF0 φ hφ hφc
  have hF : CapFn x₀ d r η F := ⟨hFm, hFb, hF0⟩
  obtain ⟨m, hm⟩ := hFb
  have hh0 : 0 < h := hh.1
  have hF1 : ∀ y, F y ≠ 0 → ∑ j ∈ s h, χ h j y ^ 2 = 1 := fun y hy =>
    hχcap h y (by by_contra hc; exact hy (hF0 y hc))
  have hid := sum_capForm_eq hR hc₀ hC hM hK0 hconv hg hK (s h) (hχm h) (hχ1 h) hFm hm hF1 W h
    (hint h hh F hF)
  have hboxF : ∀ j ∈ s h, CapFn x₀ d r η (fun y => χ h j y * F y) := fun j hj =>
    ⟨(hχm h j).mul hFm, ⟨1 * m, fun y => by
      rw [abs_mul]
      have h1 : |χ h j y| ≤ 1 := (sq_le_one_iff_abs_le_one _).1
        ((Finset.single_le_sum (f := fun j => χ h j y ^ 2) (fun _ _ => sq_nonneg _) hj).trans
          (hχ1 h y))
      exact mul_le_mul h1 (hm y) (abs_nonneg _) zero_le_one⟩,
      fun y hy => by simp [hF0 y hy]⟩
  set Q := capForm g Dg r₀ R x₀ d r η W h F
  set D := capDefect g Dg r₀ R x₀ d r η W h (s h) (χ h) F
  have hS : c * ∑ j ∈ s h, N h (fun y => χ h j y * F y) ≤
      (h ^ 3)⁻¹ * Q - 1 / 2 * ((h ^ 3)⁻¹ * D) := by
    calc c * ∑ j ∈ s h, N h (fun y => χ h j y * F y)
        ≤ ∑ j ∈ s h, (h ^ 3)⁻¹ * capForm g Dg r₀ R x₀ d r η W h (fun y => χ h j y * F y) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj => hbox h hh F hF j hj
      _ = (h ^ 3)⁻¹ * Q - 1 / 2 * ((h ^ 3)⁻¹ * D) := by rw [← Finset.mul_sum, hid]; ring
  have hD : |(h ^ 3)⁻¹ * D| ≤ ε * N h F := by
    rw [abs_mul, abs_of_pos (by positivity)]; exact hdef h hh F hF
  have hQ := patch_absorb hc hCov (hN0 h hh F hF) hS hD (hsum h hh F hF) hε
  have hdu := hdual h hh F hF φ hφ hφc
  have hP : 0 ≤ (∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2 :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  set I := (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z)
  set P := (∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2
  have h3 : 0 < h ^ 3 := by positivity
  have key : cd * (c / (2 * Cov)) * h ^ (k + 3) * I ^ 2 =
      c / (2 * Cov) * (cd * h ^ k * I ^ 2) * h ^ 3 := by ring
  rw [key]
  have hc2 : 0 ≤ c / (2 * Cov) := by positivity
  calc c / (2 * Cov) * (cd * h ^ k * I ^ 2) * h ^ 3 ≤ c / (2 * Cov) * (P * N h F) * h ^ 3 := by
        gcongr
    _ = P * (c / (2 * Cov) * N h F) * h ^ 3 := by ring
    _ ≤ P * ((h ^ 3)⁻¹ * Q) * h ^ 3 := by gcongr
    _ = P * Q := by field_simp

end MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
