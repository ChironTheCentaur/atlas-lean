/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND

/-!
# GMRES for Accretive Lippmann–Schwinger Operators: Elman's Bound (`AA5`)

GMRES (Saad–Schultz 1986) on a (possibly infinite-dimensional) inner product space over `ℝ` or
`ℂ`, its comparison with restarted minimal residual `MR(1)`, and Elman's convergence bound for
coercive operators, instantiated on the accretive Lippmann–Schwinger operators of Track A
Steps 39 (3D Yukawa) and 40 (damped oscillatory 3D Helmholtz).

## Main results

1. **Abstract GMRES** (`Section Abstract`, any `RCLike 𝕜`, no completeness needed):
   - `krylovSpace T r m = span {T^j r | j < m}` (finite-dimensional), `IsGMRESIterate`
     (residual minimizer over `x₀ + 𝒦_m(T, r₀)`), existence `exists_isGMRESIterate`
     (orthogonal projection onto the finite-dimensional `T 𝒦_m`).
   - One-step minimal residual `norm_sub_smul_apply_sq_le`:
     `‖r − α T r‖² ≤ (1 − c²/M²) ‖r‖²` at `α = c/M²` when `c ‖v‖² ≤ Re ⟪v, T v⟫`, `‖T‖ ≤ M`.
   - `norm_gmres_le_mrStep_iterate`: GMRES ≤ restarted `MR(1)` for every step size.
   - **Elman's bound** `gmres_elman_sq`, `gmres_elman`, `gmres_elman_rpow`:
     `‖b − T x_m‖ ≤ (1 − c²/M²)^{m/2} ‖b − T x₀‖`.
2. **Symmetrized Lippmann–Schwinger** (`Section Symmetrized`, complex inner product spaces):
   `S = 1 + c R A R` (`A` accretive, `R` symmetric, `c ≥ 0`) has coercivity `1` and
   `‖S‖ ≤ 1 + c ‖A‖ ‖R‖²`; push-through `gmres_pushThrough_of_accretive_factor` transfers the
   Elman rate to the non-symmetric operator `1 − b ∘ a` whenever `b ∘ a = −ω² R² A P`, `P R = R`.
3. **Steps 39/40 instances** (`Section Instances`): `sqrtMulOp hX σ` (`R = M_{√σ}`),
   `dampedHelmholtz3D_gmres_elman` (Step 40, any accretive phase `z`, explicit constant
   `M = 1 + ω² ‖σ‖ ‖z‖ / (2 k γ)`), its absorbing case `dampedHelmholtz3D_absorbing_gmres_elman`
   (`z = i`), and `yukawa3D_gmres_elman` (Step 39, `M = 1 + ω² ‖η‖ / α²`).

## Fidelity notes

* The `L²` Lippmann–Schwinger operator `1 − b ∘ a = 1 + ω² M_σ A P_X` of Steps 39/40 is **not**
  coercive in general (`M_σ A` need not be accretive). Elman is applied to the coercive
  symmetrized operator `1 + ω² R A R` (`R = M_{√σ}`, coercivity constant `c = 1`) and transferred
  to `1 − b ∘ a` by the push-through identity; the transferred residual bound carries the extra
  factor `ω² ‖A‖ ‖R‖²`.
* All statements are in exact arithmetic. GMRES iterates are characterized by optimality, as in
  `Cslib.Algorithms.NumericalLinearAlgebra.GMRES` (real matrices); here `T` is any bounded
  operator on any inner product space over `ℝ` or `ℂ`.

## References

* S. C. Eisenstat, H. C. Elman, M. H. Schultz, *Variational iterative methods for nonsymmetric
  systems of linear equations*, SIAM J. Numer. Anal. 20 (1983), 345–357.
* H. C. Elman, *Iterative methods for large sparse nonsymmetric systems of linear equations*,
  PhD thesis, Yale University, 1982.
* Y. Saad, M. H. Schultz, *GMRES: a generalized minimal residual algorithm for solving
  nonsymmetric linear systems*, SIAM J. Sci. Stat. Comput. 7 (1986), 856–869.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set FourierTransform Metric ContinuousLinearMap
open scoped ENNReal NNReal ComplexConjugate

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND

namespace MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND


section Abstract

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Krylov space `𝒦_m(T, r) = span {r, T r, …, T^{m-1} r}`. -/
def krylovSpace (T : H →L[𝕜] H) (r : H) (m : ℕ) : Submodule 𝕜 H :=
  Submodule.span 𝕜 ((fun j : ℕ => (T ^ j) r) '' Set.Iio m)

theorem krylovSpace_mono (T : H →L[𝕜] H) (r : H) {m n : ℕ} (h : m ≤ n) :
    krylovSpace T r m ≤ krylovSpace T r n :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem self_mem_krylovSpace (T : H →L[𝕜] H) (r : H) {m : ℕ} (hm : 0 < m) :
    r ∈ krylovSpace T r m :=
  Submodule.subset_span ⟨0, hm, by simp⟩

theorem apply_mem_krylovSpace_succ {T : H →L[𝕜] H} {r v : H} {m : ℕ}
    (hv : v ∈ krylovSpace T r m) : T v ∈ krylovSpace T r (m + 1) := by
  have hle : (krylovSpace T r m).map (T : H →ₗ[𝕜] H) ≤ krylovSpace T r (m + 1) := by
    rw [krylovSpace, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨j + 1, by simp only [Set.mem_Iio] at hj ⊢; omega, ?_⟩
    simp [pow_succ']
  exact hle ⟨v, hv, rfl⟩

instance finiteDimensional_krylovSpace (T : H →L[𝕜] H) (r : H) (m : ℕ) :
    FiniteDimensional 𝕜 (krylovSpace T r m) :=
  FiniteDimensional.span_of_finite 𝕜 ((Set.finite_Iio m).image _)

/-- `x` is an `m`-th GMRES iterate for `T x = b` from `x₀`. -/
def IsGMRESIterate (T : H →L[𝕜] H) (b x₀ : H) (m : ℕ) (x : H) : Prop :=
  x - x₀ ∈ krylovSpace T (b - T x₀) m ∧
    ∀ y, y - x₀ ∈ krylovSpace T (b - T x₀) m → ‖b - T x‖ ≤ ‖b - T y‖

theorem exists_isGMRESIterate (T : H →L[𝕜] H) (b x₀ : H) (m : ℕ) :
    ∃ x, IsGMRESIterate T b x₀ m x := by
  set K := krylovSpace T (b - T x₀) m
  set W := K.map (T : H →ₗ[𝕜] H)
  have hW : IsComplete (W : Set H) := Submodule.isComplete_of_finiteDimensional W
  obtain ⟨v, hvW, hv⟩ := W.exists_norm_eq_iInf_of_complete_subspace hW (b - T x₀)
  obtain ⟨q, hq, rfl⟩ := hvW
  refine ⟨x₀ + q, by simpa using hq, fun y hy => ?_⟩
  have hx : b - T (x₀ + q) = (b - T x₀) - T q := by rw [map_add]; abel
  have hy' : b - T y = (b - T x₀) - T (y - x₀) := by rw [map_sub]; abel
  rw [hx, hy']
  change ‖(b - T x₀) - (T : H →ₗ[𝕜] H) q‖ ≤ _
  rw [hv]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    (⟨T (y - x₀), ⟨y - x₀, hy, rfl⟩⟩ : (W : Set H))

/-- Coercivity forces `c ≤ M` on a nonzero vector. -/
theorem le_of_coercive {T : H →L[𝕜] H} {c M : ℝ} (hM : ‖T‖ ≤ M)
    (hacc : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re (inner 𝕜 v (T v))) {v : H} (hv : v ≠ 0) :
    c ≤ M := by
  have hpos : 0 < ‖v‖ ^ 2 := by positivity
  have h1 : RCLike.re (inner 𝕜 v (T v)) ≤ M * ‖v‖ ^ 2 := by
    calc RCLike.re (inner 𝕜 v (T v)) ≤ ‖inner 𝕜 v (T v)‖ := RCLike.re_le_norm _
      _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
      _ ≤ ‖v‖ * (M * ‖v‖) := by gcongr
      _ = M * ‖v‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right ((hacc v).trans h1) hpos

/-- **One-step minimal residual bound** `‖r − α T r‖² ≤ (1 − c²/M²) ‖r‖²` at `α = c / M²`. -/
theorem norm_sub_smul_apply_sq_le {T : H →L[𝕜] H} {c M : ℝ} (hc : 0 < c) (hM0 : 0 < M)
    (hM : ‖T‖ ≤ M) (hacc : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re (inner 𝕜 v (T v))) (r : H) :
    ‖r - ((c / M ^ 2 : ℝ) : 𝕜) • T r‖ ^ 2 ≤ (1 - c ^ 2 / M ^ 2) * ‖r‖ ^ 2 := by
  set a : ℝ := c / M ^ 2 with ha_def
  have ha : 0 ≤ a := by positivity
  rw [@norm_sub_sq 𝕜, inner_smul_right, RCLike.re_ofReal_mul, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg ha]
  have hs := hacc r
  have hq : ‖T r‖ ≤ M * ‖r‖ := (T.le_opNorm r).trans (by gcongr)
  have hq2 : ‖T r‖ ^ 2 ≤ M ^ 2 * ‖r‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hq 2
    nlinarith [this]
  have hM2 : 0 < M ^ 2 := by positivity
  have e1 : a * M ^ 2 = c := by rw [ha_def]; field_simp
  have key : ‖r‖ ^ 2 - 2 * (a * RCLike.re (inner 𝕜 r (T r))) + (a * ‖T r‖) ^ 2 ≤
      ‖r‖ ^ 2 - 2 * (a * (c * ‖r‖ ^ 2)) + a ^ 2 * (M ^ 2 * ‖r‖ ^ 2) := by
    have h1 : a * (c * ‖r‖ ^ 2) ≤ a * RCLike.re (inner 𝕜 r (T r)) :=
      mul_le_mul_of_nonneg_left hs ha
    have h2 : (a * ‖T r‖) ^ 2 ≤ a ^ 2 * (M ^ 2 * ‖r‖ ^ 2) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hq2 (sq_nonneg a)
    linarith
  refine key.trans (le_of_eq ?_)
  have h1 : a ^ 2 * M ^ 2 = c ^ 2 / M ^ 2 := by rw [ha_def]; field_simp
  have h2 : a * c = c ^ 2 / M ^ 2 := by rw [ha_def]; field_simp
  linear_combination (‖r‖ ^ 2) * (h1 - 2 * h2)

/-- The minimal-residual step `r ↦ r − α T r` (one step of restarted GMRES(1)). -/
def mrStep (T : H →L[𝕜] H) (α : 𝕜) (r : H) : H := r - α • T r

/-- The `m`-fold MR(1) residual is `r₀ − T q` with `q` in the Krylov space `𝒦_m(T, r₀)`. -/
theorem exists_krylov_mrStep_iterate (T : H →L[𝕜] H) (α : 𝕜) (r₀ : H) (m : ℕ) :
    ∃ q ∈ krylovSpace T r₀ m, (mrStep T α)^[m] r₀ = r₀ - T q := by
  induction m with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ m ih =>
    obtain ⟨q, hq, he⟩ := ih
    refine ⟨q + α • (r₀ - T q), add_mem (krylovSpace_mono T r₀ (Nat.le_succ m) hq)
      (Submodule.smul_mem _ _ (sub_mem (self_mem_krylovSpace T r₀ m.succ_pos)
        (apply_mem_krylovSpace_succ hq))), ?_⟩
    rw [Function.iterate_succ_apply', he, mrStep]
    simp only [map_add, map_smul, map_sub]
    abel

/-- Geometric decay of the MR(1) residual: `‖(r ↦ r − α T r)^[m] r₀‖² ≤ (1 − c²/M²)^m ‖r₀‖²`. -/
theorem norm_mrStep_iterate_sq_le {T : H →L[𝕜] H} {c M : ℝ} (hc : 0 < c) (hM0 : 0 < M)
    (hM : ‖T‖ ≤ M) (hacc : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re (inner 𝕜 v (T v)))
    (hcM : c ≤ M) (r₀ : H) (m : ℕ) :
    ‖(mrStep T ((c / M ^ 2 : ℝ) : 𝕜))^[m] r₀‖ ^ 2 ≤ (1 - c ^ 2 / M ^ 2) ^ m * ‖r₀‖ ^ 2 := by
  have hρ : 0 ≤ 1 - c ^ 2 / M ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hc.le hcM 2
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    calc _ ≤ (1 - c ^ 2 / M ^ 2) * ‖(mrStep T ((c / M ^ 2 : ℝ) : 𝕜))^[m] r₀‖ ^ 2 :=
          norm_sub_smul_apply_sq_le hc hM0 hM hacc _
      _ ≤ (1 - c ^ 2 / M ^ 2) * ((1 - c ^ 2 / M ^ 2) ^ m * ‖r₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hρ
      _ = _ := by ring

/-- **GMRES ≤ restarted minimal residual**: the GMRES residual is at most the `m`-fold MR(1)
residual for every step size `α`. -/
theorem norm_gmres_le_mrStep_iterate {T : H →L[𝕜] H} {b x₀ x : H} {m : ℕ}
    (hx : IsGMRESIterate T b x₀ m x) (α : 𝕜) :
    ‖b - T x‖ ≤ ‖(mrStep T α)^[m] (b - T x₀)‖ := by
  obtain ⟨q, hq, he⟩ := exists_krylov_mrStep_iterate T α (b - T x₀) m
  have h := hx.2 (x₀ + q) (by simpa using hq)
  have he' : b - T (x₀ + q) = (b - T x₀) - T q := by rw [map_add]; abel
  rwa [he', ← he] at h

/-- **Elman's bound (squared form)**: if `c ‖v‖² ≤ Re ⟪v, T v⟫` and `‖T‖ ≤ M`, every `m`-th
GMRES iterate satisfies `‖b − T x_m‖² ≤ (1 − c²/M²)^m ‖b − T x₀‖²`. -/
theorem gmres_elman_sq {T : H →L[𝕜] H} {c M : ℝ} (hc : 0 < c) (hM0 : 0 < M)
    (hM : ‖T‖ ≤ M) (hacc : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re (inner 𝕜 v (T v)))
    {b x₀ x : H} {m : ℕ} (hx : IsGMRESIterate T b x₀ m x) :
    ‖b - T x‖ ^ 2 ≤ (1 - c ^ 2 / M ^ 2) ^ m * ‖b - T x₀‖ ^ 2 := by
  by_cases h0 : b - T x₀ = 0
  · have h := hx.2 x₀ (by simp)
    rw [h0, norm_zero] at h
    rw [h0, norm_eq_zero.mp (le_antisymm h (norm_nonneg _))]
    simp
  have hcM := le_of_coercive hM hacc h0
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_gmres_le_mrStep_iterate hx ((c / M ^ 2 : ℝ) : 𝕜)) 2).trans
    (norm_mrStep_iterate_sq_le hc hM0 hM hacc hcM _ m)

/-- **Elman's bound**: `‖b − T x_m‖ ≤ √(1 − c²/M²)^m ‖b − T x₀‖`. -/
theorem gmres_elman {T : H →L[𝕜] H} {c M : ℝ} (hc : 0 < c) (hM0 : 0 < M)
    (hM : ‖T‖ ≤ M) (hacc : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re (inner 𝕜 v (T v)))
    {b x₀ x : H} {m : ℕ} (hx : IsGMRESIterate T b x₀ m x) :
    ‖b - T x‖ ≤ Real.sqrt (1 - c ^ 2 / M ^ 2) ^ m * ‖b - T x₀‖ := by
  have h := gmres_elman_sq hc hM0 hM hacc hx
  by_cases hρ : 0 ≤ 1 - c ^ 2 / M ^ 2
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hρ]
    exact h
  · -- a negative contraction factor forces a zero initial residual
    by_cases h0 : b - T x₀ = 0
    · have h' := hx.2 x₀ (by simp)
      rw [h0, norm_zero] at h' ⊢
      simpa using h'
    · exact absurd (by
        have hcM := le_of_coercive hM hacc h0
        rw [sub_nonneg, div_le_one (by positivity)]
        exact pow_le_pow_left₀ hc.le hcM 2) hρ

/-- **Elman's bound, real-exponent form** `‖r_m‖ ≤ (1 − c²/M²)^{m/2} ‖r₀‖`. -/
theorem gmres_elman_rpow {T : H →L[𝕜] H} {c M : ℝ} (hc : 0 < c) (hM0 : 0 < M)
    (hM : ‖T‖ ≤ M) (hacc : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re (inner 𝕜 v (T v)))
    {b x₀ x : H} {m : ℕ} (hx : IsGMRESIterate T b x₀ m x) :
    ‖b - T x‖ ≤ (1 - c ^ 2 / M ^ 2) ^ ((m : ℝ) / 2) * ‖b - T x₀‖ := by
  by_cases hρ : 0 ≤ 1 - c ^ 2 / M ^ 2
  · have h := gmres_elman hc hM0 hM hacc hx
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hρ, one_div_mul_eq_div] at h
  · by_cases h0 : b - T x₀ = 0
    · have h' := hx.2 x₀ (by simp)
      rw [h0, norm_zero] at h' ⊢
      simpa using h'
    · exact absurd (by
        have hcM := le_of_coercive hM hacc h0
        rw [sub_nonneg, div_le_one (by positivity)]
        exact pow_le_pow_left₀ hc.le hcM 2) hρ

end Abstract


section Symmetrized

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The symmetrized Lippmann–Schwinger operator `1 + c R A R` is coercive with constant `1`. -/
theorem re_inner_one_add_smul_RAR_ge (A R : H →L[ℂ] H)
    (hA : ∀ v : H, 0 ≤ (inner ℂ v (A v)).re)
    (hR : ∀ u v : H, inner ℂ (R u) v = inner ℂ u (R v)) {c : ℝ} (hc : 0 ≤ c) (v : H) :
    1 * ‖v‖ ^ 2 ≤ RCLike.re (inner ℂ v ((1 + (c : ℂ) • R.comp (A.comp R)) v)) := by
  simp only [one_mul, add_apply, one_apply_eq_self, smul_apply,
    ContinuousLinearMap.comp_apply, inner_add_right, inner_smul_right, RCLike.re_to_complex,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow]
  rw [← hR v (A (R v))]
  have h0 : 0 ≤ c * (inner ℂ (R v) (A (R v))).re := mul_nonneg hc (hA (R v))
  linarith only [h0]

/-- `‖1 + c R A R‖ ≤ 1 + c ‖A‖ ‖R‖²`. -/
theorem norm_one_add_smul_RAR_le (A R : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) :
    ‖1 + (c : ℂ) • R.comp (A.comp R)‖ ≤ 1 + c * ‖A‖ * ‖R‖ ^ 2 := by
  refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  calc c * ‖R.comp (A.comp R)‖ ≤ c * (‖R‖ * (‖A‖ * ‖R‖)) :=
        mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))) hc
    _ = c * ‖A‖ * ‖R‖ ^ 2 := by ring

/-- **Elman's bound for the symmetrized accretive Lippmann–Schwinger operator**
`S = 1 + c R A R` (`A` accretive, `R` symmetric, `c ≥ 0`): with `M = 1 + c ‖A‖ ‖R‖²`,
`‖b − S x_m‖ ≤ √(1 − 1/M²)^m ‖b − S x₀‖` for every GMRES iterate. -/
theorem gmres_elman_one_add_smul_RAR (A R : H →L[ℂ] H)
    (hA : ∀ v : H, 0 ≤ (inner ℂ v (A v)).re)
    (hR : ∀ u v : H, inner ℂ (R u) v = inner ℂ u (R v)) {c : ℝ} (hc : 0 ≤ c)
    {b x₀ x : H} {m : ℕ}
    (hx : IsGMRESIterate (1 + (c : ℂ) • R.comp (A.comp R)) b x₀ m x) :
    ‖b - (1 + (c : ℂ) • R.comp (A.comp R)) x‖ ≤
      Real.sqrt (1 - 1 / (1 + c * ‖A‖ * ‖R‖ ^ 2) ^ 2) ^ m *
        ‖b - (1 + (c : ℂ) • R.comp (A.comp R)) x₀‖ := by
  have h := gmres_elman one_pos (by positivity) (norm_one_add_smul_RAR_le A R hc)
    (re_inner_one_add_smul_RAR_ge A R hA hR hc) hx
  rwa [one_pow] at h

/-- Push-through residual identity: for `u = f − R w`,
`f − (1 + R B) u = R ((1 + B R) w − B f)`. -/
theorem sub_one_add_comp_apply_sub (R B : H →L[ℂ] H) (f w : H) :
    f - (1 + R.comp B) (f - R w) = R ((1 + B.comp R) w - B f) := by
  simp only [add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub, map_add]
  abel

/-- **GMRES for the (non-symmetric) Lippmann–Schwinger operator `1 − b ∘ a` by push-through.**
Whenever `b ∘ a = −ω² R² A P` with `A` accretive, `R` symmetric, `P R = R` and `‖P‖ ≤ 1`
(the factorization of Track A Steps 39/40), run GMRES from `0` on the coercive symmetrized system
`(1 + ω² R A R) w = ω² R A P f`; then `u_m = f − R w_m` has residual
`‖f − (1 − b ∘ a) u_m‖ ≤ ω² ‖A‖ ‖R‖² · √(1 − 1/M²)^m · ‖f‖`, `M = 1 + ω² ‖A‖ ‖R‖²`. -/
theorem gmres_pushThrough_of_accretive_factor {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] (a : H →L[ℂ] U) (b : U →L[ℂ] H) (R A P : H →L[ℂ] H) (ω : ℝ)
    (hA : ∀ v : H, 0 ≤ (inner ℂ v (A v)).re)
    (hR : ∀ u v : H, inner ℂ (R u) v = inner ℂ u (R v))
    (hPR : P.comp R = R) (hP : ‖P‖ ≤ 1)
    (hba : b.comp a = -(((ω ^ 2 : ℝ) : ℂ)) • (R.comp R).comp (A.comp P))
    (f : H) {m : ℕ} {w : H}
    (hw : IsGMRESIterate (1 + ((ω ^ 2 : ℝ) : ℂ) • R.comp (A.comp R))
      (((((ω ^ 2 : ℝ) : ℂ)) • R).comp (A.comp P) f) 0 m w) :
    ‖f - (1 - b.comp a) (f - R w)‖ ≤
      ω ^ 2 * ‖A‖ * ‖R‖ ^ 2 *
        Real.sqrt (1 - 1 / (1 + ω ^ 2 * ‖A‖ * ‖R‖ ^ 2) ^ 2) ^ m * ‖f‖ := by
  set B : H →L[ℂ] H := ((((ω ^ 2 : ℝ) : ℂ)) • R).comp (A.comp P) with hB
  have h1 : 1 - b.comp a = 1 + R.comp B := by
    rw [hba]; ext1 u; simp [B, sub_eq_add_neg]
  have h2 : 1 + B.comp R = 1 + ((ω ^ 2 : ℝ) : ℂ) • R.comp (A.comp R) := by
    ext1 u
    have hu : P (R u) = R u := congrArg (fun T : H →L[ℂ] H => T u) hPR
    simp [B, hu]
  have helm := gmres_elman_one_add_smul_RAR A R hA hR (sq_nonneg ω) hw
  rw [map_zero, sub_zero] at helm
  have hBf : ‖B f‖ ≤ ω ^ 2 * ‖R‖ * ‖A‖ * ‖f‖ := by
    calc ‖B f‖ ≤ ‖B‖ * ‖f‖ := B.le_opNorm f
      _ ≤ (ω ^ 2 * ‖R‖ * ‖A‖) * ‖f‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖B‖ ≤ ‖(((ω ^ 2 : ℝ) : ℂ)) • R‖ * ‖A.comp P‖ := opNorm_comp_le _ _
          _ ≤ (ω ^ 2 * ‖R‖) * (‖A‖ * 1) := by
            refine mul_le_mul ?_ ((opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left hP (norm_nonneg _))) (norm_nonneg _) (by positivity)
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
          _ = ω ^ 2 * ‖R‖ * ‖A‖ := by ring
  rw [h1, sub_one_add_comp_apply_sub, h2]
  set ρ := Real.sqrt (1 - 1 / (1 + ω ^ 2 * ‖A‖ * ‖R‖ ^ 2) ^ 2) ^ m
  have hρ : 0 ≤ ρ := by positivity
  calc ‖R ((1 + ((ω ^ 2 : ℝ) : ℂ) • R.comp (A.comp R)) w - B f)‖
      ≤ ‖R‖ * ‖(1 + ((ω ^ 2 : ℝ) : ℂ) • R.comp (A.comp R)) w - B f‖ := R.le_opNorm _
    _ = ‖R‖ * ‖B f - (1 + ((ω ^ 2 : ℝ) : ℂ) • R.comp (A.comp R)) w‖ := by rw [norm_sub_rev]
    _ ≤ ‖R‖ * (ρ * ‖B f‖) := mul_le_mul_of_nonneg_left helm (norm_nonneg _)
    _ ≤ ‖R‖ * (ρ * (ω ^ 2 * ‖R‖ * ‖A‖ * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBf hρ) (norm_nonneg _)
    _ = _ := by ring

/-- Exact push-through: if `(1 + ω² R A R) w = ω² R A P f` then `(1 − b ∘ a)(f − R w) = f`. -/
theorem one_sub_comp_apply_pushThrough_eq {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] (a : H →L[ℂ] U) (b : U →L[ℂ] H) (R A P : H →L[ℂ] H) (ω : ℝ)
    (hPR : P.comp R = R)
    (hba : b.comp a = -(((ω ^ 2 : ℝ) : ℂ)) • (R.comp R).comp (A.comp P)) (f w : H)
    (hw : (1 + ((ω ^ 2 : ℝ) : ℂ) • R.comp (A.comp R)) w =
      ((((ω ^ 2 : ℝ) : ℂ)) • R).comp (A.comp P) f) :
    (1 - b.comp a) (f - R w) = f := by
  set B : H →L[ℂ] H := ((((ω ^ 2 : ℝ) : ℂ)) • R).comp (A.comp P) with hB
  have h1 : 1 - b.comp a = 1 + R.comp B := by
    rw [hba]; ext1 u; simp [B, sub_eq_add_neg]
  have h2 : 1 + B.comp R = 1 + ((ω ^ 2 : ℝ) : ℂ) • R.comp (A.comp R) := by
    ext1 u
    have hu : P (R u) = R u := congrArg (fun T : H →L[ℂ] H => T u) hPR
    simp [B, hu]
  have h := sub_one_add_comp_apply_sub R B f w
  rw [h2, hw, sub_self, map_zero, ← h1, sub_eq_zero] at h
  exact h.symm

end Symmetrized

section Instances

/-! ### The multiplier `R = M_{√σ}` of a nonnegative contrast -/

/-- Pointwise square root `x ↦ √(Re (1_X σ)(x))` of a contrast profile. -/
def sqrtProfile (X : Set R3) (σ : LInfR3 X) : R3 → ℂ :=
  fun x => ((Real.sqrt (X.indicator (σ : R3 → ℂ) x).re : ℝ) : ℂ)

theorem aestronglyMeasurable_indicator_LInfR3 {X : Set R3} (hX : MeasurableSet X)
    (σ : LInfR3 X) : AEStronglyMeasurable (X.indicator (σ : R3 → ℂ)) volume :=
  (aestronglyMeasurable_indicator_iff hX).mpr (Lp.aestronglyMeasurable σ)

/-- `‖(1_X σ)(x)‖ ≤ ‖σ‖_∞` almost everywhere. -/
theorem ae_norm_indicator_LInfR3_le' {X : Set R3} (hX : MeasurableSet X) (σ : LInfR3 X) :
    ∀ᵐ x ∂(volume : Measure R3), ‖X.indicator (σ : R3 → ℂ) x‖ ≤ ‖σ‖ := by
  have hres : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖(σ : R3 → ℂ) x‖ ≤ ‖σ‖ := by
    have h := ae_le_eLpNormEssSup (f := (σ : R3 → ℂ)) (μ := (volume : Measure R3).restrict X)
    filter_upwards [h] with x hx
    have hfin : eLpNormEssSup (σ : R3 → ℂ) ((volume : Measure R3).restrict X) ≠ ⊤ := by
      have hm := (Lp.memLp σ).eLpNorm_ne_top
      rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable σ)] at hm
    have hσ_eq : ‖σ‖ = (eLpNormEssSup (σ : R3 → ℂ) ((volume : Measure R3).restrict X)).toReal := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable σ)]
    rw [hσ_eq]
    have h2 := ENNReal.toReal_mono hfin hx
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
  filter_upwards [(ae_restrict_iff' hX).mp hres] with x hx
  by_cases hmem : x ∈ X
  · rw [Set.indicator_of_mem hmem]; exact hx hmem
  · rw [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg σ

theorem aestronglyMeasurable_sqrtProfile {X : Set R3} (hX : MeasurableSet X) (σ : LInfR3 X) :
    AEStronglyMeasurable (sqrtProfile X σ) volume :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable
        (aestronglyMeasurable_indicator_LInfR3 hX σ)))

theorem ae_norm_sqrtProfile_le {X : Set R3} (hX : MeasurableSet X) (σ : LInfR3 X) :
    ∀ᵐ x ∂(volume : Measure R3), ‖sqrtProfile X σ x‖ ≤ Real.sqrt ‖σ‖ := by
  filter_upwards [ae_norm_indicator_LInfR3_le' hX σ] with x hx
  rw [sqrtProfile, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((Complex.re_le_norm _).trans hx)

/-- The symmetric multiplier `R = M_{√σ}` on `L²(ℝ³)`. -/
def sqrtMulOp {X : Set R3} (hX : MeasurableSet X) (σ : LInfR3 X) : L2R 3 →L[ℂ] L2R 3 :=
  mulBoundedL2Op (sqrtProfile X σ) (aestronglyMeasurable_sqrtProfile hX σ) (Real.sqrt_nonneg _)
    (ae_norm_sqrtProfile_le hX σ)

theorem norm_sqrtMulOp_le {X : Set R3} (hX : MeasurableSet X) (σ : LInfR3 X) :
    ‖sqrtMulOp hX σ‖ ≤ Real.sqrt ‖σ‖ := by
  unfold sqrtMulOp mulBoundedL2Op
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

theorem sqrtMulOp_symm {X : Set R3} (hX : MeasurableSet X) (σ : LInfR3 X) (u v : L2R 3) :
    inner ℂ (sqrtMulOp hX σ u) v = inner ℂ u (sqrtMulOp hX σ v) :=
  mulBoundedL2Op_symm _ _ _ _ (Eventually.of_forall fun _ => Complex.ofReal_im _) u v

theorem spatialProj_comp_sqrtMulOp {X : Set R3} (hX : MeasurableSet X) (σ : LInfR3 X) :
    (spatialProj X hX).comp (sqrtMulOp hX σ) = sqrtMulOp hX σ := by
  ext1 u
  apply Lp.ext
  filter_upwards [spatialProj_coeFn X hX (sqrtMulOp hX σ u),
    mulBoundedL2Op_coeFn (sqrtProfile X σ) (aestronglyMeasurable_sqrtProfile hX σ)
      (Real.sqrt_nonneg _) (ae_norm_sqrtProfile_le hX σ) u] with x hsp hru
  change ((spatialProj X hX) (sqrtMulOp hX σ u) : R3 → ℂ) x = (sqrtMulOp hX σ u : R3 → ℂ) x
  rw [hsp]
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    change 0 = (mulBoundedL2Op _ _ _ _ u : R3 → ℂ) x
    rw [hru]
    simp [sqrtProfile, Set.indicator_of_notMem hx]

/-- `R ∘ R = M_{1_X σ}` for a nonnegative real contrast `σ`. -/
theorem sqrtMulOp_comp_self {X : Set R3} (hX : MeasurableSet X) (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    (sqrtMulOp hX σ).comp (sqrtMulOp hX σ) =
      mulBoundedL2Op (X.indicator (σ : R3 → ℂ)) (aestronglyMeasurable_indicator_LInfR3 hX σ)
        (norm_nonneg σ) (ae_norm_indicator_LInfR3_le' hX σ) := by
  have hmσ_nn : ∀ᵐ x ∂(volume : Measure R3),
      0 ≤ (X.indicator (σ : R3 → ℂ) x).re ∧ (X.indicator (σ : R3 → ℂ) x).im = 0 := by
    filter_upwards [(ae_restrict_iff' hX).mp hσ_nn] with x hx
    by_cases hmem : x ∈ X
    · rw [Set.indicator_of_mem hmem]; exact hx hmem
    · rw [Set.indicator_of_notMem hmem]; simp
  unfold sqrtMulOp
  ext1 u
  apply Lp.ext
  filter_upwards [mulBoundedL2Op_coeFn (sqrtProfile X σ) (aestronglyMeasurable_sqrtProfile hX σ)
      (Real.sqrt_nonneg _) (ae_norm_sqrtProfile_le hX σ)
      (mulBoundedL2Op (sqrtProfile X σ) (aestronglyMeasurable_sqrtProfile hX σ)
        (Real.sqrt_nonneg _) (ae_norm_sqrtProfile_le hX σ) u),
    mulBoundedL2Op_coeFn (sqrtProfile X σ) (aestronglyMeasurable_sqrtProfile hX σ)
      (Real.sqrt_nonneg _) (ae_norm_sqrtProfile_le hX σ) u,
    mulBoundedL2Op_coeFn (X.indicator (σ : R3 → ℂ)) (aestronglyMeasurable_indicator_LInfR3 hX σ)
      (norm_nonneg σ) (ae_norm_indicator_LInfR3_le' hX σ) u, hmσ_nn] with x h1 h2 h3 ⟨hre, him⟩
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3]
  have hsq : sqrtProfile X σ x * sqrtProfile X σ x = X.indicator (σ : R3 → ℂ) x := by
    rw [sqrtProfile, ← Complex.ofReal_mul, Real.mul_self_sqrt hre]
    exact Complex.ext rfl (by simpa using him.symm)
  rw [← mul_assoc, hsq]

/-! ### Step 40: damped oscillatory 3D Helmholtz -/

/-- The symmetrized Step 40 operator `S = 1 + ω² R ((−z) H_{k,γ}) R`, `R = M_{√σ}`. -/
def dampedSymLSOp {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) {X : Set R3} (hX : MeasurableSet X)
    (ω : ℝ) (z : ℂ) (σ : LInfR3 X) : L2R 3 →L[ℂ] L2R 3 :=
  1 + ((ω ^ 2 : ℝ) : ℂ) • (sqrtMulOp hX σ).comp
    (((-z) • dampedHelmholtzFourierOp3D hk hγ).comp (sqrtMulOp hX σ))

/-- The symmetrized right-hand side `ω² R ((−z) H_{k,γ}) P_X f`. -/
def dampedSymLSRhs {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) {X : Set R3} (hX : MeasurableSet X)
    (ω : ℝ) (z : ℂ) (σ : LInfR3 X) (f : L2R 3) : L2R 3 :=
  ((((ω ^ 2 : ℝ) : ℂ)) • sqrtMulOp hX σ).comp
    (((-z) • dampedHelmholtzFourierOp3D hk hγ).comp (spatialProj X hX)) f

/-- Factorization of the Step 40 operator: `b ∘ a = −ω² R² ((−z) H_{k,γ}) P_X`. -/
theorem dampedHelmholtz3D_comp_eq {k γ R : ℝ} (hk : 0 < k) (hγ : 0 < γ) {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω : ℝ)
    (z : ℂ) (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    (scatteredSourceOp 0 0 hX (z • lInfToSupportedL2ND hX hR hXsub σ)).comp
        (((ω ^ 2 : ℝ) : ℂ) • dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub) =
      -(((ω ^ 2 : ℝ) : ℂ)) • ((sqrtMulOp hX σ).comp (sqrtMulOp hX σ)).comp
        (((-z) • dampedHelmholtzFourierOp3D hk hγ).comp (spatialProj X hX)) := by
  set η_star : SupportedL2 X hX := z • lInfToSupportedL2ND hX hR hXsub σ
  have hb_smul : scatteredSourceOp 0 0 hX η_star =
      z • scatteredSourceOp 0 0 hX (lInfToSupportedL2ND hX hR hXsub σ) := by
    ext1 u
    apply Lp.ext
    filter_upwards [scatteredSourceOp_coeFn 0 0 hX η_star u,
      Lp.coeFn_smul z (scatteredSourceOp 0 0 hX (lInfToSupportedL2ND hX hR hXsub σ) u),
      scatteredSourceOp_coeFn 0 0 hX (lInfToSupportedL2ND hX hR hXsub σ) u,
      Lp.coeFn_smul z (lInfToSupportedL2ND hX hR hXsub σ : L2R 3)] with x h1 h2 h3 hη
    simp only [smul_apply]
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    by_cases hx : x ∈ X
    · simp only [η_star, scatteredSourceFun, Set.indicator_of_mem hx, Submodule.coe_smul, hη,
        Pi.smul_apply, smul_eq_mul]; ring
    · simp [scatteredSourceFun, Set.indicator_of_notMem hx]
  rw [sqrtMulOp_comp_self hX σ hσ_nn]
  have hsc := scatteredSource_comp_dampedHelmholtzL2ToLInf_eq hk hγ hX hR hXsub σ
    (aestronglyMeasurable_indicator_LInfR3 hX σ) (ae_norm_indicator_LInfR3_le' hX σ)
  ext1 u
  rw [hb_smul]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_smul, map_smul, map_neg, smul_neg,
    neg_neg]
  have hsc_u := congrArg (fun T : L2R 3 →L[ℂ] L2R 3 => T u) hsc
  simp only [ContinuousLinearMap.comp_apply] at hsc_u
  rw [hsc_u]

/-- Monotonicity of the Elman factor `√(1 − 1/M²)^m` in `M ≥ 1`. -/
theorem sqrt_one_sub_inv_sq_pow_le {M M' : ℝ} (hM : 1 ≤ M) (hMM' : M ≤ M') (m : ℕ) :
    Real.sqrt (1 - 1 / M ^ 2) ^ m ≤ Real.sqrt (1 - 1 / M' ^ 2) ^ m := by
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) m
  have h1 : 0 < M ^ 2 := by positivity
  have h2 : M ^ 2 ≤ M' ^ 2 := pow_le_pow_left₀ (by linarith) hMM' 2
  have := one_div_le_one_div_of_le h1 h2
  linarith

/-- **Elman–GMRES on the literal damped 3D Helmholtz Lippmann–Schwinger operator (Step 40).**
For `k, γ > 0`, any accretive phase `z` (`0 ≤ Re((−z) Ĥ_{k,γ}(ξ))` for all `ξ`), any
nonnegative contrast `σ` and any `f ∈ L²(ℝ³)`: if `w` is an `m`-th GMRES iterate from `0` for the
symmetrized system `S w = ω² R (−z) H P_X f` (`S = 1 + ω² R (−z) H R`, `R = M_{√σ}`), then
`u_m = f − R w` solves `(1 − b ∘ a) u = f` up to the residual
`‖f − (1 − b ∘ a) u_m‖ ≤ K · √(1 − 1/(1 + K)²)^m · ‖f‖`, `K = ω² ‖σ‖ ‖z‖ / (2 k γ)`. -/
theorem dampedHelmholtz3D_gmres_elman {k γ R : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (ω : ℝ) (z : ℂ) (hz : ∀ ξ : R3, 0 ≤ ((-z) * dampedHelmholtzSymbol k γ ξ).re)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (f : L2R 3) {m : ℕ} {w : L2R 3}
    (hw : IsGMRESIterate (dampedSymLSOp hk hγ hX ω z σ) (dampedSymLSRhs hk hγ hX ω z σ f) 0 m w) :
    let a : L2R 3 →L[ℂ] LInfR3 X :=
      ((ω ^ 2 : ℝ) : ℂ) • dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub
    let b : LInfR3 X →L[ℂ] L2R 3 :=
      scatteredSourceOp 0 0 hX (z • lInfToSupportedL2ND hX hR hXsub σ)
    ‖f - (1 - b.comp a) (f - sqrtMulOp hX σ w)‖ ≤
      ω ^ 2 * ‖σ‖ * (‖z‖ * (2 * k * γ)⁻¹) *
        Real.sqrt (1 - 1 / (1 + ω ^ 2 * ‖σ‖ * (‖z‖ * (2 * k * γ)⁻¹)) ^ 2) ^ m * ‖f‖ := by
  intro a b
  set A : L2R 3 →L[ℂ] L2R 3 := (-z) • dampedHelmholtzFourierOp3D hk hγ
  set Rop := sqrtMulOp hX σ
  have hA_acc : ∀ u : L2R 3, 0 ≤ (inner ℂ u (A u)).re :=
    re_inner_smul_dampedHelmholtzFourierOp3D_nonneg hk hγ (-z) hz
  have hA_norm : ‖A‖ ≤ ‖z‖ * (2 * k * γ)⁻¹ := by
    simp only [A]
    rw [norm_smul, norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_dampedHelmholtzFourierOp3D_le hk hγ) (norm_nonneg z)
  have hR_sq : ‖Rop‖ ^ 2 ≤ ‖σ‖ := by
    calc ‖Rop‖ ^ 2 ≤ Real.sqrt ‖σ‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sqrtMulOp_le hX σ) 2
      _ = ‖σ‖ := Real.sq_sqrt (norm_nonneg _)
  have h := gmres_pushThrough_of_accretive_factor a b Rop A (spatialProj X hX) ω hA_acc
    (sqrtMulOp_symm hX σ) (spatialProj_comp_sqrtMulOp hX σ) (norm_spatialProj_le_one X hX)
    (dampedHelmholtz3D_comp_eq hk hγ hX hR hXsub ω z σ hσ_nn) f hw
  set K := ω ^ 2 * ‖σ‖ * (‖z‖ * (2 * k * γ)⁻¹)
  have hKA : ω ^ 2 * ‖A‖ * ‖Rop‖ ^ 2 ≤ K := by
    calc ω ^ 2 * ‖A‖ * ‖Rop‖ ^ 2 = ω ^ 2 * ‖Rop‖ ^ 2 * ‖A‖ := by ring
      _ ≤ ω ^ 2 * ‖σ‖ * (‖z‖ * (2 * k * γ)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR_sq (sq_nonneg ω)) hA_norm (norm_nonneg _)
          (by positivity)
  have hK0 : 0 ≤ ω ^ 2 * ‖A‖ * ‖Rop‖ ^ 2 := by positivity
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul hKA
    (sqrt_one_sub_inv_sq_pow_le (by linarith) (by linarith) m) (by positivity)
    (by linarith)) (norm_nonneg _)

/-- Existence of the Step 40 GMRES iterates for every `m`. -/
theorem exists_dampedHelmholtz3D_gmres_iterate {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    {X : Set R3} (hX : MeasurableSet X) (ω : ℝ) (z : ℂ) (σ : LInfR3 X) (f : L2R 3) (m : ℕ) :
    ∃ w, IsGMRESIterate (dampedSymLSOp hk hγ hX ω z σ) (dampedSymLSRhs hk hγ hX ω z σ f) 0 m w :=
  exists_isGMRESIterate _ _ _ _

/-- **Absorbing case `η = i σ` of Step 40** (`z = i`, `K = ω² ‖σ‖ / (2 k γ)`). -/
theorem dampedHelmholtz3D_absorbing_gmres_elman {k γ R : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (ω : ℝ) (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (f : L2R 3) {m : ℕ} {w : L2R 3}
    (hw : IsGMRESIterate (dampedSymLSOp hk hγ hX ω Complex.I σ)
      (dampedSymLSRhs hk hγ hX ω Complex.I σ f) 0 m w) :
    let a : L2R 3 →L[ℂ] LInfR3 X :=
      ((ω ^ 2 : ℝ) : ℂ) • dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub
    let b : LInfR3 X →L[ℂ] L2R 3 :=
      scatteredSourceOp 0 0 hX (Complex.I • lInfToSupportedL2ND hX hR hXsub σ)
    ‖f - (1 - b.comp a) (f - sqrtMulOp hX σ w)‖ ≤
      ω ^ 2 * ‖σ‖ * (2 * k * γ)⁻¹ *
        Real.sqrt (1 - 1 / (1 + ω ^ 2 * ‖σ‖ * (2 * k * γ)⁻¹) ^ 2) ^ m * ‖f‖ := by
  have h := dampedHelmholtz3D_gmres_elman hk hγ hX hR hXsub ω Complex.I
    (fun ξ => (neg_I_mul_dampedHelmholtzSymbol_re_pos hk hγ ξ).le) σ hσ_nn f hw
  simpa only [Complex.norm_I, one_mul] using h

/-! ### Step 39: 3D Yukawa -/

theorem lInfToSupportedL2ND_coeFn_R3' {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    ((lInfToSupportedL2ND hX hR hXsub η : SupportedL2 X hX) : L2R 3) =ᵐ[volume]
      X.indicator (η : R3 → ℂ) := by
  rw [lInfToSupportedL2ND_coe]
  filter_upwards [contrastExtL2ND_coeFn hX hR hXsub η] with x hx
  rw [hx]
  by_cases hmem : x ∈ X <;> simp [contrastExtND, hmem]

/-- Intertwining for Step 39: `b ∘ yukawaL2ToLInfOp = M_{1_X η} (−Δ + α²)⁻¹ P_X`. -/
theorem scatteredSource_comp_yukawaL2ToLInf_eq' {α R : ℝ} (hα : 0 < α)
    {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : LInfR3 X) :
    (scatteredSourceOp 0 0 hX (lInfToSupportedL2ND hX hR hXsub η)).comp
        (yukawaL2ToLInfOp hα hX hR hXsub) =
      (mulBoundedL2Op (X.indicator (η : R3 → ℂ)) (aestronglyMeasurable_indicator_LInfR3 hX η)
        (norm_nonneg η) (ae_norm_indicator_LInfR3_le' hX η)).comp
        ((yukawaFourierOp3D hα).comp (spatialProj X hX)) := by
  ext1 f
  let g_f : R3 → ℂ := X.indicator (f : R3 → ℂ)
  have hgf2 : MemLp g_f 2 volume := (Lp.memLp f).indicator hX.nullMeasurableSet
  have hvolX : volume X < ⊤ :=
    lt_of_le_of_lt (measure_mono hXsub)
      (by rw [volume_closedBall_R3 0 hR.le]; exact ENNReal.ofReal_lt_top)
  have hgf1 : Integrable g_f volume := by
    have : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hvolX⟩
    have hres2 : MemLp (f : R3 → ℂ) 2 ((volume : Measure R3).restrict X) := (Lp.memLp f).restrict X
    have hres1 : IntegrableOn (f : R3 → ℂ) X volume := hres2.integrable one_le_two
    exact hres1.integrable_indicator hX
  obtain ⟨_, hconv2, hconv_eq⟩ := yukawaConv_memLp_and_eq_fourierOp hα hgf1 hgf2
  have hsp_eq : spatialProj X hX f = hgf2.toLp g_f := by
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX f, hgf2.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hraw_eq : ∀ x : R3, yukawaL2ToLInfRaw α X f x =
      ∫ y : R3, yukawaGreen3D α (x - y) * g_f y := fun x => by
    unfold yukawaL2ToLInfRaw
    rw [← integral_indicator hX]
    congr with y
    by_cases hy : y ∈ X <;> simp [g_f, hy]
  have hcoe_X : ∀ᵐ x ∂(volume : Measure R3), x ∈ X →
      (yukawaL2ToLInfOp hα hX hR hXsub f : R3 → ℂ) x =
        (yukawaFourierOp3D hα (spatialProj X hX f) : R3 → ℂ) x := by
    have h1 : ∀ᵐ x ∂(volume : Measure R3), x ∈ X →
        (yukawaL2ToLInfOp hα hX hR hXsub f : R3 → ℂ) x = yukawaL2ToLInfRaw α X f x :=
      (ae_restrict_iff' hX).mp (yukawaL2ToLInfOp_coeFn hα hX hR hXsub f)
    have h2 : (yukawaFourierOp3D hα (spatialProj X hX f) : R3 → ℂ) =ᵐ[volume]
        fun x => ∫ y : R3, yukawaGreen3D α (x - y) * g_f y := by
      rw [hsp_eq, ← hconv_eq hconv2]
      exact hconv2.coeFn_toLp
    filter_upwards [h1, h2] with x hx1 hx2 hxX
    rw [hx1 hxX, hraw_eq x, hx2]
  apply Lp.ext
  simp only [ContinuousLinearMap.comp_apply]
  filter_upwards [scatteredSourceOp_coeFn 0 0 hX (lInfToSupportedL2ND hX hR hXsub η)
      (yukawaL2ToLInfOp hα hX hR hXsub f),
    mulBoundedL2Op_coeFn (X.indicator (η : R3 → ℂ)) (aestronglyMeasurable_indicator_LInfR3 hX η)
      (norm_nonneg η) (ae_norm_indicator_LInfR3_le' hX η)
      (yukawaFourierOp3D hα (spatialProj X hX f)),
    lInfToSupportedL2ND_coeFn_R3' hX hR hXsub η, hcoe_X] with x h1 h2 hηx hux
  rw [h1, h2]
  by_cases hx : x ∈ X
  · simp only [scatteredSourceFun, Set.indicator_of_mem hx, planeWaveFun, neg_zero,
      inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [hηx, Set.indicator_of_mem hx, hux hx]
  · simp [scatteredSourceFun, Set.indicator_of_notMem hx]

/-- `‖(−Δ + α²)⁻¹‖_{L² → L²} ≤ α⁻²` (Plancherel). -/
theorem norm_yukawaFourierOp3D_le {α : ℝ} (hα : 0 < α) :
    ‖yukawaFourierOp3D hα‖ ≤ α⁻¹ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hiso1 : ‖yukawaFourierOp3D hα u‖ = ‖𝓕 (yukawaFourierOp3D hα u)‖ :=
    ((Lp.fourierTransformₗᵢ R3 ℂ).norm_map _).symm
  have hiso2 : ‖(𝓕 u : L2R 3)‖ = ‖u‖ := (Lp.fourierTransformₗᵢ R3 ℂ).norm_map u
  rw [hiso1, fourier_yukawaFourierOp3D hα u]
  have hle := (mulBoundedL2Op (yukawaSymbol α) (continuous_yukawaSymbol hα).aestronglyMeasurable
    (sq_nonneg α⁻¹) (Eventually.of_forall (norm_yukawaSymbol_le hα))).le_opNorm (𝓕 u)
  have hM : ‖mulBoundedL2Op (yukawaSymbol α) (continuous_yukawaSymbol hα).aestronglyMeasurable
      (sq_nonneg α⁻¹) (Eventually.of_forall (norm_yukawaSymbol_le hα))‖ ≤ α⁻¹ ^ 2 :=
    LinearMap.mkContinuous_norm_le _ (sq_nonneg _) _
  calc ‖mulBoundedL2Op _ _ _ _ (𝓕 u)‖
      ≤ α⁻¹ ^ 2 * ‖(𝓕 u : L2R 3)‖ :=
        hle.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    _ = α⁻¹ ^ 2 * ‖u‖ := by rw [hiso2]

/-- The symmetrized Step 39 operator `S = 1 + ω² R (−Δ + α²)⁻¹ R`, `R = M_{√η}`. -/
def yukawaSymLSOp {α : ℝ} (hα : 0 < α) {X : Set R3} (hX : MeasurableSet X) (ω : ℝ)
    (η : LInfR3 X) : L2R 3 →L[ℂ] L2R 3 :=
  1 + ((ω ^ 2 : ℝ) : ℂ) • (sqrtMulOp hX η).comp ((yukawaFourierOp3D hα).comp (sqrtMulOp hX η))

/-- The symmetrized Step 39 right-hand side `ω² R (−Δ + α²)⁻¹ P_X f`. -/
def yukawaSymLSRhs {α : ℝ} (hα : 0 < α) {X : Set R3} (hX : MeasurableSet X) (ω : ℝ)
    (η : LInfR3 X) (f : L2R 3) : L2R 3 :=
  ((((ω ^ 2 : ℝ) : ℂ)) • sqrtMulOp hX η).comp ((yukawaFourierOp3D hα).comp (spatialProj X hX)) f

/-- **Elman–GMRES on the literal 3D Yukawa Lippmann–Schwinger operator (Step 39).** For every
nonnegative real contrast `η`, every `ω` and `f`, with `a = −ω² V_α`, `b = M_η` as in Step 39's
`isUnit_one_sub_G_yukawa3D_of_nonneg`: the GMRES iterate `w` of the symmetrized system gives
`‖f − (1 − b ∘ a)(f − R w)‖ ≤ K · √(1 − 1/(1 + K)²)^m · ‖f‖`, `K = ω² ‖η‖ / α²`. -/
theorem yukawa3D_gmres_elman {α R : ℝ} (hα : 0 < α) {X : Set R3} (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω : ℝ) (η : LInfR3 X)
    (hη_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (η x).re ∧ (η x).im = 0)
    (f : L2R 3) {m : ℕ} {w : L2R 3}
    (hw : IsGMRESIterate (yukawaSymLSOp hα hX ω η) (yukawaSymLSRhs hα hX ω η f) 0 m w) :
    let a : L2R 3 →L[ℂ] LInfR3 X := -(((ω ^ 2 : ℝ) : ℂ)) • yukawaL2ToLInfOp hα hX hR hXsub
    let b : LInfR3 X →L[ℂ] L2R 3 := scatteredSourceOp 0 0 hX (lInfToSupportedL2ND hX hR hXsub η)
    ‖f - (1 - b.comp a) (f - sqrtMulOp hX η w)‖ ≤
      ω ^ 2 * ‖η‖ * α⁻¹ ^ 2 * Real.sqrt (1 - 1 / (1 + ω ^ 2 * ‖η‖ * α⁻¹ ^ 2) ^ 2) ^ m * ‖f‖ := by
  intro a b
  set A := yukawaFourierOp3D hα
  set Rop := sqrtMulOp hX η
  have hba : b.comp a = -(((ω ^ 2 : ℝ) : ℂ)) • (Rop.comp Rop).comp (A.comp (spatialProj X hX)) := by
    simp only [Rop, sqrtMulOp_comp_self hX η hη_nn, a, b, ContinuousLinearMap.comp_smul,
      scatteredSource_comp_yukawaL2ToLInf_eq' hα hX hR hXsub η, A]
  have hR_sq : ‖Rop‖ ^ 2 ≤ ‖η‖ := by
    calc ‖Rop‖ ^ 2 ≤ Real.sqrt ‖η‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sqrtMulOp_le hX η) 2
      _ = ‖η‖ := Real.sq_sqrt (norm_nonneg _)
  have h := gmres_pushThrough_of_accretive_factor a b Rop A (spatialProj X hX) ω
    (re_inner_yukawaFourierOp3D_nonneg hα) (sqrtMulOp_symm hX η)
    (spatialProj_comp_sqrtMulOp hX η) (norm_spatialProj_le_one X hX) hba f hw
  have hKA : ω ^ 2 * ‖A‖ * ‖Rop‖ ^ 2 ≤ ω ^ 2 * ‖η‖ * α⁻¹ ^ 2 := by
    calc ω ^ 2 * ‖A‖ * ‖Rop‖ ^ 2 = ω ^ 2 * ‖Rop‖ ^ 2 * ‖A‖ := by ring
      _ ≤ ω ^ 2 * ‖η‖ * α⁻¹ ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR_sq (sq_nonneg ω)) (norm_yukawaFourierOp3D_le hα)
          (norm_nonneg _) (by positivity)
  have hK0 : 0 ≤ ω ^ 2 * ‖A‖ * ‖Rop‖ ^ 2 := by positivity
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul hKA
    (sqrt_one_sub_inv_sq_pow_le (by linarith) (by linarith) m) (by positivity)
    (by linarith)) (norm_nonneg _)

/-! ### Why symmetrize: `1 + R² A` need not be coercive -/

/-- Skew (hence accretive) witness `v ↦ (−4 v₁, 4 v₀)` on `ℂ²`. -/
def witnessSkewOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-4 * v 1, 4 * v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

/-- Symmetric witness `v ↦ (v₀, 0)` (orthogonal projection) on `ℂ²`. -/
def witnessProjOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

theorem witnessSkewOp_accretive (v : EuclideanSpace ℂ (Fin 2)) :
    0 ≤ (inner ℂ v (witnessSkewOp v)).re := by
  simp [witnessSkewOp, PiLp.inner_apply, Fin.sum_univ_two]
  linarith

theorem witnessProjOp_symm (u v : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (witnessProjOp u) v = inner ℂ u (witnessProjOp v) := by
  simp [witnessProjOp, PiLp.inner_apply, Fin.sum_univ_two]

/-- **The unsymmetrized Lippmann–Schwinger form `1 + R² A` is not coercive in general**, even
with `A` accretive and `R` symmetric (`ω = 1`, `P = 1`): `Re ⟪v, (1 + R² A) v⟫ = −2 < 0` at
`v = (1, 1)`, so no `c > 0` makes Elman's hypothesis hold, whereas `1 + R A R` is always
`1`-coercive (`re_inner_one_add_smul_RAR_ge`). -/
theorem not_coercive_one_add_sq_comp_witness :
    RCLike.re (inner ℂ (!₂[1, 1] : EuclideanSpace ℂ (Fin 2))
        ((1 + (witnessProjOp.comp witnessProjOp).comp witnessSkewOp) !₂[1, 1])) < 0 ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℂ (Fin 2),
        c * ‖v‖ ^ 2 ≤ RCLike.re (inner ℂ v
          ((1 + (witnessProjOp.comp witnessProjOp).comp witnessSkewOp) v)) := by
  have hn : ‖(!₂[1, 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two]; norm_num
  have hneg : RCLike.re (inner ℂ (!₂[1, 1] : EuclideanSpace ℂ (Fin 2))
      ((1 + (witnessProjOp.comp witnessProjOp).comp witnessSkewOp) !₂[1, 1])) < 0 := by
    have hT : (witnessProjOp.comp witnessProjOp).comp witnessSkewOp
        (!₂[1, 1] : EuclideanSpace ℂ (Fin 2)) = !₂[-4, 0] := by
      ext i; fin_cases i <;> simp [witnessProjOp, witnessSkewOp]
    have hi : RCLike.re (inner ℂ (!₂[1, 1] : EuclideanSpace ℂ (Fin 2))
        (!₂[-4, 0] : EuclideanSpace ℂ (Fin 2))) = -4 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two]
    rw [add_apply, one_apply_eq_self, hT, inner_add_right, map_add, hi,
      inner_self_eq_norm_sq (𝕜 := ℂ), hn]
    norm_num
  refine ⟨hneg, fun ⟨c, hc, h⟩ => ?_⟩
  have h1 := h !₂[1, 1]
  rw [hn] at h1
  linarith

end Instances

end MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND
