/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-!
# Tikhonov-Regularized Closed-Form Inverse Born Series & Optimal Linear Noise Rate

Bridge 4, Track C3 toward the closed-form solution to the nonlinear inverse scattering problem of
diffraction tomography. Replaces the exact left inverse `K₁⁺` of the first-Born operator (which
need not exist, or may be badly conditioned) by the **Tikhonov-regularized inverse**
`K_λ = (A* A + λ I)⁻¹ A*` of an arbitrary bounded first-Born operator `A : E →L[ℂ] F` between
complex Hilbert spaces, and plugs it into the closed-form Inverse Born Series of
`InverseBornSeries` with the noisy-data machinery of `DoublyTruncatedNoisyTomography`.

## Main definitions

* `tikhonovNormalOp A λ = A* A + λ I` and `tikhonovInverse A λ = (A* A + λ I)⁻¹ A*`. The inverse
  is `Ring.inverse` in the Banach algebra `E →L[ℂ] E`; it is a genuine two-sided inverse for
  `λ > 0` because `re ⟪(A* A + λ I) x, x⟫ = ‖A x‖² + λ ‖x‖² ≥ λ ‖x‖²` (`isUnit_tikhonovNormalOp`).

## Main theorems

1. **Operator bounds for `K_λ`.**
   * `norm_tikhonovInverse_le`: unconditionally `‖K_λ‖ ≤ (2 √λ)⁻¹`.
   * `norm_tikhonovInverse_le_of_coercive`: if `c ‖η‖ ≤ ‖A η‖` and `λ ≤ c²`, then
     `‖K_λ‖ ≤ c / (c² + λ)`.
   * `norm_tikhonovInverse_comp_sub_id_le`: if `c ‖η‖ ≤ ‖A η‖` (`c ≥ 0`), then the
     regularization bias satisfies `‖K_λ A - I‖ ≤ λ / (c² + λ)`.
2. **Approximate-inverse Inverse Born error law**
   (`norm_invBornPartialSum_sub_le_of_approxInverse`): for ANY bounded preconditioner `K`
   (`‖K‖ ≤ κ`, not necessarily a left inverse), every contrast `η` in the critical ball and every
   noisy dataset `‖ϕ_δ - Φ(η)‖ ≤ δ` in the data ball, the `N`-term closed-form reconstruction obeys
   the three-term law `bias + noise + truncation`:
   `‖η_N(ϕ_δ) - η‖ ≤ (1 - L)⁻¹ ‖K A - I‖ ‖η‖ + (1 - L)⁻¹ κ δ + ρ^{N+1} ∑' n, ‖η_n(ρ⁻¹ ϕ_δ)‖`.
3. **Tikhonov specialization** (`norm_tikhonovBorn_sub_le`): with `K = K_λ`, under coercivity and
   `λ ≤ c²`, the bias term is `≤ (1 - L)⁻¹ (λ / (c² + λ)) ‖η‖` and `κ = c / (c² + λ)`.
4. **Optimal parameter choice and linear rate** (`exists_optimal_linear_rate_tikhonovBorn`): with
   `λ(δ) = c² δ` and `N(δ) = ⌈log δ / log ρ⌉`, `‖η_{N(δ)}(ϕ_δ) - η‖ ≤ C_opt δ` for all small
   `δ > 0`.
5. **FUP-gapped 3D Helmholtz specialization** (`helmholtz3D_firstBorn_coercive`,
   `helmholtz3D_tikhonovBorn_optimal_rate`, `helmholtz3D_fup_tikhonovBorn_optimal_rate`): the
   single-view 3D outgoing Helmholtz first-Born operator is coercive with constant
   `c = 1 - α` whenever `‖P_X P_Y‖ ≤ α < 1`; with Cohen's FUP this is `c = 1 - C h^β`, and the
   Tikhonov-regularized closed-form Inverse Born Series achieves the optimal `O(δ)` rate.

## Fidelity notes

* `‖K_λ‖ ≤ c / (c² + λ)` is stated under the extra hypothesis `λ ≤ c²`. Without it the claim is
  false: the singular values of `K_λ` are `σ / (σ² + λ)` for singular values `σ ≥ c` of `A`, and
  for `A = √λ • I` with `c < √λ` one gets `‖K_λ‖ = (2 √λ)⁻¹ > c / (c² + λ)`. The unconditional
  bound is `norm_tikhonovInverse_le`.
* `K_λ` is not a left inverse of `A`, so the exact-recovery theorems of `InverseBornSeries`
  (which assume `K₁⁺ ∘ K₁ = id`) do not apply. Instead the error law carries an explicit bias term
  `‖K_λ A - I‖ ‖η‖`, controlled by `norm_tikhonovInverse_comp_sub_id_le`.
* In the optimal-rate theorem the contrast hypothesis uses `ρ / 8` (instead of `ρ / 4` in
  `DoublyTruncatedNoisyTomography`), because `K_λ A ≠ I` costs a factor `2` in the a-priori data
  bound `‖K_λ A η‖ ≤ 2 ‖η‖`.
* The 3D Helmholtz specialization is single-view: its data space `L²(ℝ³)` is a Hilbert space.
  The multi-angle data space `ι → L²(ℝ³)` carries the sup norm, which is not an inner-product
  norm, so the adjoint `A*` is not available there.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-! ### Section 1: The Tikhonov-regularized inverse `K_λ = (A* A + λ I)⁻¹ A*` -/

section Tikhonov

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Tikhonov normal operator `A* A + λ I`. -/
def tikhonovNormalOp (A : E →L[ℂ] F) (lam : ℝ) : E →L[ℂ] E :=
  (ContinuousLinearMap.adjoint A).comp A + (lam : ℂ) • ContinuousLinearMap.id ℂ E

theorem tikhonovNormalOp_apply (A : E →L[ℂ] F) (lam : ℝ) (x : E) :
    tikhonovNormalOp A lam x = ContinuousLinearMap.adjoint A (A x) + (lam : ℂ) • x := rfl

/-- Energy identity `re ⟪(A* A + λ I) x, x⟫ = ‖A x‖² + λ ‖x‖²`. -/
theorem re_inner_tikhonovNormalOp_self (A : E →L[ℂ] F) (lam : ℝ) (x : E) :
    RCLike.re ⟪tikhonovNormalOp A lam x, x⟫_ℂ = ‖A x‖ ^ 2 + lam * ‖x‖ ^ 2 := by
  rw [tikhonovNormalOp_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    inner_smul_left, map_add, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- For `λ > 0` the normal operator `A* A + λ I` is invertible in `E →L[ℂ] E`. -/
theorem isUnit_tikhonovNormalOp (A : E →L[ℂ] F) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (tikhonovNormalOp A lam) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := Real.toNNReal lam)
    (Real.toNNReal_pos.mpr hlam) fun x => ?_
  rw [Real.coe_toNNReal _ hlam.le]
  calc ‖x‖ ^ 2 * lam ≤ ‖A x‖ ^ 2 + lam * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖A x‖]
    _ = RCLike.re ⟪tikhonovNormalOp A lam x, x⟫_ℂ := (re_inner_tikhonovNormalOp_self A lam x).symm
    _ ≤ ‖⟪tikhonovNormalOp A lam x, x⟫_ℂ‖ := RCLike.re_le_norm _

/-- The **Tikhonov-regularized inverse** `K_λ = (A* A + λ I)⁻¹ A*`. -/
def tikhonovInverse (A : E →L[ℂ] F) (lam : ℝ) : F →L[ℂ] E :=
  (Ring.inverse (tikhonovNormalOp A lam)).comp (ContinuousLinearMap.adjoint A)

/-- Normal equation `(A* A + λ I) (K_λ y) = A* y`. -/
theorem tikhonovNormalOp_tikhonovInverse (A : E →L[ℂ] F) {lam : ℝ} (hlam : 0 < lam) (y : F) :
    tikhonovNormalOp A lam (tikhonovInverse A lam y) = ContinuousLinearMap.adjoint A y := by
  have h := Ring.mul_inverse_cancel _ (isUnit_tikhonovNormalOp A hlam)
  have h' := congrArg (fun T : E →L[ℂ] E => T (ContinuousLinearMap.adjoint A y)) h
  simpa [tikhonovInverse] using h'

/-- Energy inequality `‖A x‖² + λ ‖x‖² ≤ ‖y‖ ‖A x‖` for `x = K_λ y`. -/
theorem tikhonov_energy_le (A : E →L[ℂ] F) {lam : ℝ} (hlam : 0 < lam) (y : F) :
    ‖A (tikhonovInverse A lam y)‖ ^ 2 + lam * ‖tikhonovInverse A lam y‖ ^ 2 ≤
      ‖y‖ * ‖A (tikhonovInverse A lam y)‖ := by
  rw [← re_inner_tikhonovNormalOp_self A lam (tikhonovInverse A lam y),
    tikhonovNormalOp_tikhonovInverse A hlam, ContinuousLinearMap.adjoint_inner_left]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- **Unconditional Tikhonov bound** `‖K_λ‖ ≤ (2 √λ)⁻¹` for every bounded `A` and `λ > 0`. -/
theorem norm_tikhonovInverse_le (A : E →L[ℂ] F) {lam : ℝ} (hlam : 0 < lam) :
    ‖tikhonovInverse A lam‖ ≤ (2 * Real.sqrt lam)⁻¹ := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hE := tikhonov_energy_le A hlam y
  have ha : 0 ≤ ‖A (tikhonovInverse A lam y)‖ := norm_nonneg _
  have ht : 0 ≤ ‖tikhonovInverse A lam y‖ := norm_nonneg _
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0] at hE
    have h1 : lam * ‖tikhonovInverse A lam y‖ ^ 2 ≤ 0 := by nlinarith
    have h2 : ‖tikhonovInverse A lam y‖ ^ 2 ≤ 0 := by nlinarith
    have h3 : ‖tikhonovInverse A lam y‖ = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _))
    rw [h3, zero_mul]
    exact norm_nonneg _
  · have hamgm : 2 * Real.sqrt lam * ‖tikhonovInverse A lam y‖ * ‖A (tikhonovInverse A lam y)‖ ≤
        ‖A (tikhonovInverse A lam y)‖ ^ 2 + lam * ‖tikhonovInverse A lam y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖A (tikhonovInverse A lam y)‖ -
        Real.sqrt lam * ‖tikhonovInverse A lam y‖)]
    have hmul : (‖tikhonovInverse A lam y‖ * (2 * Real.sqrt lam)) *
        ‖A (tikhonovInverse A lam y)‖ ≤ ‖y‖ * ‖A (tikhonovInverse A lam y)‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hpos

/-- **Coercive Tikhonov bound** `‖K_λ‖ ≤ c / (c² + λ)` when `c ‖η‖ ≤ ‖A η‖` and `0 < λ ≤ c²`.
(The hypothesis `λ ≤ c²` is necessary; see the module docstring.) -/
theorem norm_tikhonovInverse_le_of_coercive (A : E →L[ℂ] F) {c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (hlam_le : lam ≤ c ^ 2) (hcoer : ∀ η : E, c * ‖η‖ ≤ ‖A η‖) :
    ‖tikhonovInverse A lam‖ ≤ c / (c ^ 2 + lam) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hE := tikhonov_energy_le A hlam y
  have hco := hcoer (tikhonovInverse A lam y)
  have ha : 0 ≤ ‖A (tikhonovInverse A lam y)‖ := norm_nonneg _
  have ht : 0 ≤ ‖tikhonovInverse A lam y‖ := norm_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0] at hco
    have h3 : ‖tikhonovInverse A lam y‖ = 0 := by nlinarith
    rw [h3, zero_mul]
    positivity
  · have h1 : c * (c * ‖tikhonovInverse A lam y‖) ≤ c * ‖A (tikhonovInverse A lam y)‖ :=
      mul_le_mul_of_nonneg_left hco hc.le
    have h2 : lam * ‖tikhonovInverse A lam y‖ ≤ c ^ 2 * ‖tikhonovInverse A lam y‖ :=
      mul_le_mul_of_nonneg_right hlam_le ht
    have hfac : 0 ≤ ‖A (tikhonovInverse A lam y)‖ * c - lam * ‖tikhonovInverse A lam y‖ := by
      nlinarith
    have hkey : ‖A (tikhonovInverse A lam y)‖ * ‖tikhonovInverse A lam y‖ * (c ^ 2 + lam) ≤
        c * (‖A (tikhonovInverse A lam y)‖ ^ 2 + lam * ‖tikhonovInverse A lam y‖ ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hco) hfac]
    have hE' : c * (‖A (tikhonovInverse A lam y)‖ ^ 2 + lam * ‖tikhonovInverse A lam y‖ ^ 2) ≤
        c * (‖y‖ * ‖A (tikhonovInverse A lam y)‖) := mul_le_mul_of_nonneg_left hE hc.le
    have hmul : (‖tikhonovInverse A lam y‖ * (c ^ 2 + lam)) * ‖A (tikhonovInverse A lam y)‖ ≤
        (c * ‖y‖) * ‖A (tikhonovInverse A lam y)‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul hpos

/-- **Tikhonov regularization bias** `‖K_λ A - I‖ ≤ λ / (c² + λ)` under `c ‖η‖ ≤ ‖A η‖`. -/
theorem norm_tikhonovInverse_comp_sub_id_le (A : E →L[ℂ] F) {c lam : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) (hcoer : ∀ η : E, c * ‖η‖ ≤ ‖A η‖) :
    ‖(tikhonovInverse A lam).comp A - ContinuousLinearMap.id ℂ E‖ ≤ lam / (c ^ 2 + lam) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  have hT : tikhonovNormalOp A lam (tikhonovInverse A lam (A η) - η) = -((lam : ℂ) • η) := by
    rw [map_sub, tikhonovNormalOp_tikhonovInverse A hlam, tikhonovNormalOp_apply]
    abel
  have hre := re_inner_tikhonovNormalOp_self A lam (tikhonovInverse A lam (A η) - η)
  rw [hT] at hre
  have hle : RCLike.re ⟪-((lam : ℂ) • η), tikhonovInverse A lam (A η) - η⟫_ℂ ≤
      lam * ‖η‖ * ‖tikhonovInverse A lam (A η) - η‖ := by
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (le_of_eq ?_))
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hco := hcoer (tikhonovInverse A lam (A η) - η)
  have hgoal : ((tikhonovInverse A lam).comp A - ContinuousLinearMap.id ℂ E) η =
      tikhonovInverse A lam (A η) - η := rfl
  rw [hgoal, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rcases (norm_nonneg (tikhonovInverse A lam (A η) - η)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    positivity
  · have hsq : c ^ 2 * ‖tikhonovInverse A lam (A η) - η‖ ^ 2 ≤
        ‖A (tikhonovInverse A lam (A η) - η)‖ ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hco
      nlinarith
    have hmul : (‖tikhonovInverse A lam (A η) - η‖ * (c ^ 2 + lam)) *
        ‖tikhonovInverse A lam (A η) - η‖ ≤
        (lam * ‖η‖) * ‖tikhonovInverse A lam (A η) - η‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul hpos

end Tikhonov

/-! ### Section 2: Inverse Born Series with an approximate (non-left-inverse) preconditioner -/

section ApproxInverseBorn

private lemma contraction_mono {r g R R' : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g) (hR : 0 ≤ R)
    (hRR' : R ≤ R') (hgR' : g * R' < 1) :
    r * (g * R * (2 - g * R) / (1 - g * R) ^ 2) ≤
      r * (g * R' * (2 - g * R') / (1 - g * R') ^ 2) := by
  have hgR_le : g * R ≤ g * R' := mul_le_mul_of_nonneg_left hRR' hg
  have h1mR' : 0 < 1 - g * R' := sub_pos.mpr hgR'
  have hnum_le : g * R * (2 - g * R) ≤ g * R' * (2 - g * R') := by
    have hfac : g * R' * (2 - g * R') - g * R * (2 - g * R) =
        (g * R' - g * R) * (2 - g * R' - g * R) := by ring
    have hnn : 0 ≤ (g * R' - g * R) * (2 - g * R' - g * R) :=
      mul_nonneg (sub_nonneg.mpr hgR_le) (by nlinarith [mul_nonneg hg hR])
    linarith
  have hnum_nn : 0 ≤ g * R' * (2 - g * R') :=
    mul_nonneg (mul_nonneg hg (hR.trans hRR')) (by linarith)
  have hden_le : (1 - g * R') ^ 2 ≤ (1 - g * R) ^ 2 :=
    pow_le_pow_left₀ h1mR'.le (by linarith) 2
  exact mul_le_mul_of_nonneg_left (div_le_div₀ hnum_nn hnum_le (sq_pos_of_pos h1mR') hden_le) hr

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Lipschitz contraction constant `L(R)` of the regularized fixed-point map is `< 1` on the
critical contrast ball. -/
theorem invBorn_contraction_lt_one (S : LippmannSchwingerSystem 𝕜 E U F) {κ R : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (hgR : ‖S.G‖ * R < sharpContrastRadius (κ * ‖S.M‖ * ‖S.u₀‖)) :
    κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2 < 1 := by
  set rκ := κ * ‖S.M‖ * ‖S.u₀‖
  have hrκ : 0 ≤ rκ := by positivity
  have hgR1 : ‖S.G‖ * R < 1 := hgR.trans_le (sharpContrastRadius_le_one rκ)
  have h1m_pos : 0 < 1 - ‖S.G‖ * R := sub_pos.mpr hgR1
  have hGR : 0 ≤ ‖S.G‖ * R := mul_nonneg (norm_nonneg S.G) hR
  rw [div_lt_one (sq_pos_of_pos h1m_pos)]
  have hgt : Real.sqrt (rκ / (1 + rκ)) < 1 - ‖S.G‖ * R := by
    rw [sharpContrastRadius] at hgR; linarith
  have hsq : rκ / (1 + rκ) < (1 - ‖S.G‖ * R) ^ 2 := by
    calc rκ / (1 + rκ) = Real.sqrt (rκ / (1 + rκ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < (1 - ‖S.G‖ * R) ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
  have hmul : rκ < (1 - ‖S.G‖ * R) ^ 2 * (1 + rκ) := (div_lt_iff₀ (by linarith)).mp hsq
  have hlhs : κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) =
      rκ * (‖S.G‖ * R) * (2 - ‖S.G‖ * R) := by dsimp only [rκ]; ring
  rw [hlhs]; nlinarith

/-- Monotonicity of the contraction constant `L(R)` in the radius `R`. -/
theorem invBorn_contraction_mono (S : LippmannSchwingerSystem 𝕜 E U F) {κ R R' : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hRR' : R ≤ R') (hgR' : ‖S.G‖ * R' < 1) :
    κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2 ≤
      κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R' * (2 - ‖S.G‖ * R') / (1 - ‖S.G‖ * R') ^ 2 := by
  have h := contraction_mono (r := κ * ‖S.M‖ * ‖S.u₀‖) (by positivity) (norm_nonneg S.G) hR
    hRR' hgR'
  calc κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
      = κ * ‖S.M‖ * ‖S.u₀‖ * (‖S.G‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2) := by ring
    _ ≤ κ * ‖S.M‖ * ‖S.u₀‖ * (‖S.G‖ * R' * (2 - ‖S.G‖ * R') / (1 - ‖S.G‖ * R') ^ 2) := h
    _ = κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R' * (2 - ‖S.G‖ * R') / (1 - ‖S.G‖ * R') ^ 2 := by ring

variable [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]

/-- **Three-term `bias + noise + truncation` error law for an approximate preconditioner.**
For ANY bounded `K : F →L[𝕜] E` with `‖K‖ ≤ κ` (not necessarily a left inverse of the first-Born
operator), any true contrast `η` in the critical ball
`‖S.G‖ · ‖η‖ < sharpContrastRadius (κ · ‖S.M‖ · ‖S.u₀‖)` and any noisy dataset
`‖ϕ_δ - S.forwardMap η‖ ≤ δ` with `‖S.G‖ · ‖K ϕ_δ‖ < ρ · sharpDataRadius (κ · ‖S.M‖ · ‖S.u₀‖)`
(`0 < ρ < 1`), the `N`-term closed-form reconstruction satisfies `L < 1` and
`‖η_N(ϕ_δ) - η‖ ≤ (1 - L)⁻¹ ‖K K₁ - I‖ ‖η‖ + (1 - L)⁻¹ κ δ + ρ^{N+1} ∑' n, ‖η_n(ρ⁻¹ ϕ_δ)‖`. -/
theorem norm_invBornPartialSum_sub_le_of_approxInverse (S : LippmannSchwingerSystem 𝕜 E U F)
    {κ ρ δ : ℝ} (hκ : 0 ≤ κ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (K : F →L[𝕜] E) (hK : ‖K‖ ≤ κ)
    {η : E} (hη : ‖S.G‖ * ‖η‖ < sharpContrastRadius (κ * ‖S.M‖ * ‖S.u₀‖))
    {ϕ_δ : F} (hnoise : ‖ϕ_δ - S.forwardMap η‖ ≤ δ)
    (hϕδ : ‖S.G‖ * ‖K ϕ_δ‖ < ρ * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖)) (N : ℕ) :
    let R := max ‖S.invBornSum K ϕ_δ‖ ‖η‖
    let L := κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
    L < 1 ∧ ‖invBornPartialSum S K ϕ_δ N - η‖ ≤
      (1 - L)⁻¹ * ‖K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E‖ * ‖η‖ +
      (1 - L)⁻¹ * κ * δ +
      ρ ^ (N + 1) * ∑' n : ℕ, ‖S.invBornTerm K (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ) n‖ := by
  dsimp only
  set rκ := κ * ‖S.M‖ * ‖S.u₀‖
  have hrκ : 0 ≤ rκ := by positivity
  have hrad_pos : 0 < sharpDataRadius rκ := sharpDataRadius_pos hrκ
  have hϕ_rad : ‖S.G‖ * ‖K ϕ_δ‖ < sharpDataRadius rκ := by nlinarith
  have hrK : ‖K‖ * ‖S.M‖ * ‖S.u₀‖ ≤ rκ := by dsimp only [rκ]; gcongr
  have hϕ' : ‖S.G‖ * ‖K ϕ_δ‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) :=
    hϕ_rad.trans_le (sharpDataRadius_anti (by positivity) hrK)
  have hfp := (S.invBorn_converges_and_fixedPoint K hϕ').2.2.2.2
  have hstar_crit := invBornSum_norm_lt_sharpContrastRadius_of_le S K hκ hK hϕ_rad
  set ηs := S.invBornSum K ϕ_δ
  set R := max ‖ηs‖ ‖η‖
  set L := κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hgR_crit : ‖S.G‖ * R < sharpContrastRadius rκ := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg S.G)]
    exact max_lt hstar_crit hη
  have hgR1 : ‖S.G‖ * R < 1 := hgR_crit.trans_le (sharpContrastRadius_le_one rκ)
  have hL_lt : L < 1 := invBorn_contraction_lt_one S hκ hR_nn hgR_crit
  refine ⟨hL_lt, ?_⟩
  have hη1 : ‖S.G‖ * ‖η‖ < 1 := hη.trans_le (sharpContrastRadius_le_one rκ)
  have hfw := S.forwardMap_eq_firstBorn_add_nonlinearPart hη1
  have hdecomp : ηs - η = K (ϕ_δ - S.forwardMap η) +
      (K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E) η -
      K (S.nonlinearPart ηs - S.nonlinearPart η) := by
    rw [hfw]
    simp only [map_sub, map_add, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    nth_rw 1 [hfp]
    abel
  have hlip := S.norm_nonlinearPart_sub_le hR_nn hgR1 (le_max_left _ _) (le_max_right _ _)
  have h1 : ‖K (ϕ_δ - S.forwardMap η)‖ ≤ κ * δ :=
    (K.le_opNorm _).trans (mul_le_mul hK hnoise (norm_nonneg _) hκ)
  have h2 : ‖(K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E) η‖ ≤
      ‖K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E‖ * ‖η‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖K (S.nonlinearPart ηs - S.nonlinearPart η)‖ ≤ L * ‖ηs - η‖ := by
    calc ‖K (S.nonlinearPart ηs - S.nonlinearPart η)‖
        ≤ κ * ‖S.nonlinearPart ηs - S.nonlinearPart η‖ :=
          (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
      _ ≤ κ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) /
            (1 - ‖S.G‖ * R) ^ 2 * ‖ηs - η‖) := mul_le_mul_of_nonneg_left hlip hκ
      _ = L * ‖ηs - η‖ := by dsimp only [L]; ring
  have hstep : ‖ηs - η‖ ≤ ‖K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E‖ * ‖η‖ + κ * δ +
      L * ‖ηs - η‖ := by
    calc ‖ηs - η‖
        = ‖K (ϕ_δ - S.forwardMap η) + (K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E) η -
            K (S.nonlinearPart ηs - S.nonlinearPart η)‖ := congrArg norm hdecomp
      _ ≤ ‖K (ϕ_δ - S.forwardMap η) + (K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E) η‖ +
            ‖K (S.nonlinearPart ηs - S.nonlinearPart η)‖ := norm_sub_le _ _
      _ ≤ (‖K (ϕ_δ - S.forwardMap η)‖ +
            ‖(K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E) η‖) +
            ‖K (S.nonlinearPart ηs - S.nonlinearPart η)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith
  have h1mL_pos : 0 < 1 - L := sub_pos.mpr hL_lt
  have hstab : ‖ηs - η‖ ≤
      (1 - L)⁻¹ * ‖K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E‖ * ‖η‖ +
        (1 - L)⁻¹ * κ * δ := by
    have hmul_le : (1 - L) * ‖ηs - η‖ ≤
        ‖K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E‖ * ‖η‖ + κ * δ := by linarith
    calc ‖ηs - η‖
        ≤ (‖K.comp S.firstBorn - ContinuousLinearMap.id 𝕜 E‖ * ‖η‖ + κ * δ) / (1 - L) :=
          (le_div_iff₀' h1mL_pos).mpr hmul_le
      _ = _ := by ring
  have hKρ : ‖S.G‖ * ‖K ϕ_δ‖ < ρ * sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) :=
    hϕδ.trans_le (mul_le_mul_of_nonneg_left (sharpDataRadius_anti (by positivity) hrK) hρ0.le)
  have htrunc := S.norm_invBornSum_sub_partial_le K hρ0 hρ1 hKρ N
  have htrunc' : ‖invBornPartialSum S K ϕ_δ N - ηs‖ ≤
      ρ ^ (N + 1) * ∑' n : ℕ, ‖S.invBornTerm K (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ) n‖ := by
    rw [norm_sub_rev]
    exact htrunc
  have htri : ‖invBornPartialSum S K ϕ_δ N - η‖ ≤
      ‖ηs - η‖ + ‖invBornPartialSum S K ϕ_δ N - ηs‖ := by
    simpa [add_comm, sub_add_sub_cancel] using
      norm_add_le (invBornPartialSum S K ϕ_δ N - ηs) (ηs - η)
  linarith

end ApproxInverseBorn

/-! ### Section 3: Tikhonov-regularized Inverse Born Series and optimal linear rate -/

section TikhonovBorn

variable {E U F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Tikhonov-regularized closed-form Inverse Born error law.** For a coercive first-Born operator
(`c ‖x‖ ≤ ‖K₁ x‖`) and `0 < λ ≤ c²`, the `N`-term closed-form reconstruction with preconditioner
`K_λ = (K₁* K₁ + λ I)⁻¹ K₁*` satisfies the explicit three-term law
`bias (1 - L)⁻¹ (λ / (c² + λ)) ‖η‖ + noise (1 - L)⁻¹ (c / (c² + λ)) δ + truncation`. -/
theorem norm_tikhonovBorn_sub_le (S : LippmannSchwingerSystem ℂ E U F) {c lam ρ δ : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hlam_le : lam ≤ c ^ 2)
    (hcoer : ∀ x : E, c * ‖x‖ ≤ ‖S.firstBorn x‖) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < sharpContrastRadius (c / (c ^ 2 + lam) * ‖S.M‖ * ‖S.u₀‖))
    {ϕ_δ : F} (hnoise : ‖ϕ_δ - S.forwardMap η‖ ≤ δ)
    (hϕδ : ‖S.G‖ * ‖tikhonovInverse S.firstBorn lam ϕ_δ‖ <
      ρ * sharpDataRadius (c / (c ^ 2 + lam) * ‖S.M‖ * ‖S.u₀‖)) (N : ℕ) :
    let K := tikhonovInverse S.firstBorn lam
    let R := max ‖S.invBornSum K ϕ_δ‖ ‖η‖
    let L := c / (c ^ 2 + lam) * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) /
      (1 - ‖S.G‖ * R) ^ 2
    L < 1 ∧ ‖invBornPartialSum S K ϕ_δ N - η‖ ≤
      (1 - L)⁻¹ * (lam / (c ^ 2 + lam)) * ‖η‖ + (1 - L)⁻¹ * (c / (c ^ 2 + lam)) * δ +
      ρ ^ (N + 1) * ∑' n : ℕ, ‖S.invBornTerm K (((ρ⁻¹ : ℝ) : ℂ) • ϕ_δ) n‖ := by
  dsimp only
  obtain ⟨hL, hbd⟩ := norm_invBornPartialSum_sub_le_of_approxInverse S
    (κ := c / (c ^ 2 + lam)) (by positivity) hρ0 hρ1 (tikhonovInverse S.firstBorn lam)
    (norm_tikhonovInverse_le_of_coercive _ hc hlam hlam_le hcoer) hη hnoise hϕδ N
  refine ⟨hL, hbd.trans ?_⟩
  have hbias := norm_tikhonovInverse_comp_sub_id_le S.firstBorn hc.le hlam hcoer
  have h1mL : 0 ≤ (1 - c / (c ^ 2 + lam) * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ *
      max ‖S.invBornSum (tikhonovInverse S.firstBorn lam) ϕ_δ‖ ‖η‖ *
      (2 - ‖S.G‖ * max ‖S.invBornSum (tikhonovInverse S.firstBorn lam) ϕ_δ‖ ‖η‖) /
      (1 - ‖S.G‖ * max ‖S.invBornSum (tikhonovInverse S.firstBorn lam) ϕ_δ‖ ‖η‖) ^ 2)⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr hL).le
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbias h1mL) (norm_nonneg η)
  exact add_le_add (add_le_add ht le_rfl) le_rfl

/-- **Optimal Tikhonov parameter `λ(δ) = c² δ` and optimal linear noise rate.** For a coercive
first-Born operator (`c ‖x‖ ≤ ‖K₁ x‖`, `c > 0`) and any contrast below the explicit threshold
`‖S.G‖ · ‖η‖ < (ρ / 8) · sharpDataRadius (c⁻¹ · ‖S.M‖ · ‖S.u₀‖)` (`0 < ρ < 1`), there exist
`δ₀ ∈ (0, 1]` and `C_opt ≥ 0` such that for every `δ ∈ (0, δ₀)` and every noisy dataset
`‖ϕ_δ - S.forwardMap η‖ ≤ δ`, the closed-form Inverse Born partial sum with preconditioner
`K_{c² δ}` and `N(δ) = ⌈log δ / log ρ⌉` terms satisfies
`‖η_{N(δ)}(ϕ_δ) - η‖ ≤ C_opt · δ`. -/
theorem exists_optimal_linear_rate_tikhonovBorn (S : LippmannSchwingerSystem ℂ E U F)
    {c ρ : ℝ} (hc : 0 < c) (hcoer : ∀ x : E, c * ‖x‖ ≤ ‖S.firstBorn x‖)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < (ρ / 8) * sharpDataRadius (c⁻¹ * ‖S.M‖ * ‖S.u₀‖)) :
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : F), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
        ‖invBornPartialSum S (tikhonovInverse S.firstBorn (c ^ 2 * δ)) ϕ_δ
            (optimalTruncOrder ρ δ) - η‖ ≤ C_opt * δ := by
  have hκ : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  set r := c⁻¹ * ‖S.M‖ * ‖S.u₀‖
  have hr : 0 ≤ r := by positivity
  have hx_pos : 0 < sharpDataRadius r := sharpDataRadius_pos hr
  have hx_le : sharpDataRadius r ≤ 1 := sharpDataRadius_le_one hr
  set q := ‖S.G‖ * ‖η‖
  have hq0 : 0 ≤ q := by positivity
  have hρx : ρ / 8 * sharpDataRadius r < sharpDataRadius r / 2 := by nlinarith
  have hq_half : q < sharpDataRadius r / 2 := hη.trans hρx
  have hq1 : q < 1 := by linarith
  have h1mq : 0 < 1 - q := by linarith
  have hNη : ‖S.nonlinearPart η‖ ≤ ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - q) := by
    have h := S.norm_forwardMap_sub_firstBorn_le hq1
    rwa [S.forwardMap_eq_firstBorn_add_nonlinearPart hq1, add_sub_cancel_left] at h
  have hx_inv : (1 + 2 * r) * sharpDataRadius r ≤ 1 := by
    rw [sharpDataRadius]
    have h1 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    have hprod : (Real.sqrt (1 + r) - Real.sqrt r) * (Real.sqrt (1 + r) + Real.sqrt r) = 1 := by
      nlinarith
    have hsq : (Real.sqrt (1 + r) - Real.sqrt r) ^ 2 *
        (Real.sqrt (1 + r) + Real.sqrt r) ^ 2 = 1 := by
      linear_combination (Real.sqrt (1 + r) - Real.sqrt r) *
        (Real.sqrt (1 + r) + Real.sqrt r) * hprod + hprod
    have hge : 1 + 2 * r ≤ (Real.sqrt (1 + r) + Real.sqrt r) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (1 + r) * Real.sqrt r :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hnn_sq : 0 ≤ (Real.sqrt (1 + r) - Real.sqrt r) ^ 2 := sq_nonneg _
    nlinarith
  have hGN : ‖S.G‖ * (c⁻¹ * ‖S.nonlinearPart η‖) ≤ q := by
    have h1 : ‖S.G‖ * (c⁻¹ * ‖S.nonlinearPart η‖) ≤ r * q ^ 2 / (1 - q) := by
      calc ‖S.G‖ * (c⁻¹ * ‖S.nonlinearPart η‖)
          ≤ ‖S.G‖ * (c⁻¹ * (‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - q))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNη hκ) (norm_nonneg S.G)
        _ = r * q ^ 2 / (1 - q) := by dsimp only [r, q]; ring
    have hrq_lt : r * q < 1 - q := by nlinarith
    have h2 : r * q ^ 2 / (1 - q) ≤ q := by
      rw [div_le_iff₀ h1mq]; nlinarith
    linarith
  set A := ‖S.G‖ * c⁻¹ + 1
  have hA : 0 < A := by positivity
  set δ₀ := min 1 ((ρ / 8) * sharpDataRadius r / A)
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (by positivity)
  have hδ₀_le : δ₀ ≤ 1 := min_le_left _ _
  have hGδ₀ : ‖S.G‖ * (c⁻¹ * δ₀) ≤ (ρ / 8) * sharpDataRadius r := by
    have h1 : δ₀ ≤ (ρ / 8) * sharpDataRadius r / A := min_le_right _ _
    have h2 : δ₀ * A ≤ (ρ / 8) * sharpDataRadius r := (le_div_iff₀ hA).mp h1
    have h3 : ‖S.G‖ * (c⁻¹ * δ₀) ≤ δ₀ * A := by
      have : δ₀ * A = ‖S.G‖ * (c⁻¹ * δ₀) + δ₀ := by dsimp only [A]; ring
      linarith
    linarith
  set B₁ := 2 * ‖η‖ + c⁻¹ * ‖S.nonlinearPart η‖ + c⁻¹ * δ₀
  have hB₁ : 0 ≤ B₁ := by positivity
  have hGB₁ : ‖S.G‖ * B₁ < (ρ / 2) * sharpDataRadius r := by
    have heq : ‖S.G‖ * B₁ =
        2 * q + ‖S.G‖ * (c⁻¹ * ‖S.nonlinearPart η‖) + ‖S.G‖ * (c⁻¹ * δ₀) := by
      dsimp only [B₁, q]; ring
    rw [heq]; linarith
  set a := ρ⁻¹ * B₁
  have ha : 0 ≤ a := by positivity
  have hB₁a : B₁ ≤ a := by
    calc B₁ = 1 * B₁ := (one_mul _).symm
      _ ≤ ρ⁻¹ * B₁ := mul_le_mul_of_nonneg_right ((one_le_inv₀ hρ0).mpr hρ1.le) hB₁
  have hGa : ‖S.G‖ * a < sharpDataRadius r := by
    calc ‖S.G‖ * a = ρ⁻¹ * (‖S.G‖ * B₁) := by dsimp only [a]; ring
      _ < ρ⁻¹ * ((ρ / 2) * sharpDataRadius r) := mul_lt_mul_of_pos_left hGB₁ (inv_pos.mpr hρ0)
      _ = sharpDataRadius r / 2 := by field_simp
      _ < sharpDataRadius r := by linarith
  obtain ⟨W, hW, hGW, hWb⟩ := invBorn_uniform_majorant_of_le S hκ ha hGa
  have hη_crit : q < sharpContrastRadius r :=
    (by linarith : q < sharpDataRadius r).trans_le (sharpDataRadius_le_sharpContrastRadius hr)
  set Ru := max W ‖η‖
  have hRu : 0 ≤ Ru := le_trans hW (le_max_left _ _)
  have hgRu : ‖S.G‖ * Ru < sharpContrastRadius r := by
    change ‖S.G‖ * max W ‖η‖ < _
    rw [mul_max_of_nonneg _ _ (norm_nonneg S.G)]
    exact max_lt hGW hη_crit
  have hgRu1 : ‖S.G‖ * Ru < 1 := hgRu.trans_le (sharpContrastRadius_le_one r)
  set Lu := c⁻¹ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * Ru * (2 - ‖S.G‖ * Ru) / (1 - ‖S.G‖ * Ru) ^ 2
  have hLu : Lu < 1 := invBorn_contraction_lt_one S hκ hRu hgRu
  have h1mLu : 0 < 1 - Lu := sub_pos.mpr hLu
  refine ⟨δ₀, (1 - Lu)⁻¹ * (‖η‖ + c⁻¹) + W, hδ₀_pos, hδ₀_le,
    add_nonneg (mul_nonneg (inv_nonneg.mpr h1mLu.le) (by positivity)) hW,
    fun δ ϕ_δ hδ0 hδlt hnoise => ?_⟩
  have hδ1 : δ ≤ 1 := hδlt.le.trans hδ₀_le
  have hlam : 0 < c ^ 2 * δ := by positivity
  have hlam_le : c ^ 2 * δ ≤ c ^ 2 := mul_le_of_le_one_right (sq_nonneg c) hδ1
  set K := tikhonovInverse S.firstBorn (c ^ 2 * δ)
  have hK : ‖K‖ ≤ c⁻¹ := by
    refine (norm_tikhonovInverse_le_of_coercive S.firstBorn hc hlam hlam_le hcoer).trans ?_
    have h1 : c / (c ^ 2 + c ^ 2 * δ) ≤ c / c ^ 2 :=
      div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)
    have h2 : c / c ^ 2 = c⁻¹ := by
      rw [sq, div_mul_eq_div_div, div_self hc.ne', one_div]
    linarith
  have hbias : ‖K.comp S.firstBorn - ContinuousLinearMap.id ℂ E‖ ≤ δ := by
    refine (norm_tikhonovInverse_comp_sub_id_le S.firstBorn hc.le hlam hcoer).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg δ)]
  have hKAη : ‖K (S.firstBorn η)‖ ≤ 2 * ‖η‖ := by
    have heq : K (S.firstBorn η) =
        (K.comp S.firstBorn - ContinuousLinearMap.id ℂ E) η + η := by
      simp
    rw [heq]
    have hb : ‖(K.comp S.firstBorn - ContinuousLinearMap.id ℂ E) η‖ ≤ δ * ‖η‖ :=
      ((K.comp S.firstBorn - ContinuousLinearMap.id ℂ E).le_opNorm η).trans
        (mul_le_mul_of_nonneg_right hbias (norm_nonneg _))
    have hb2 : δ * ‖η‖ ≤ ‖η‖ := mul_le_of_le_one_left (norm_nonneg _) hδ1
    calc ‖(K.comp S.firstBorn - ContinuousLinearMap.id ℂ E) η + η‖
        ≤ ‖(K.comp S.firstBorn - ContinuousLinearMap.id ℂ E) η‖ + ‖η‖ := norm_add_le _ _
      _ ≤ 2 * ‖η‖ := by linarith
  have hKϕ : ‖K ϕ_δ‖ ≤ B₁ := by
    have hsplit : K ϕ_δ =
        K (ϕ_δ - S.forwardMap η) + K (S.firstBorn η) + K (S.nonlinearPart η) := by
      rw [S.forwardMap_eq_firstBorn_add_nonlinearPart hq1, map_sub, map_add]
      abel
    have h1 : ‖K (ϕ_δ - S.forwardMap η)‖ ≤ c⁻¹ * δ :=
      (K.le_opNorm _).trans (mul_le_mul hK hnoise (norm_nonneg _) hκ)
    have h2 : ‖K (S.nonlinearPart η)‖ ≤ c⁻¹ * ‖S.nonlinearPart η‖ :=
      (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
    have h3 : c⁻¹ * δ ≤ c⁻¹ * δ₀ := mul_le_mul_of_nonneg_left hδlt.le hκ
    calc ‖K ϕ_δ‖
        = ‖K (ϕ_δ - S.forwardMap η) + K (S.firstBorn η) + K (S.nonlinearPart η)‖ := by
          rw [← hsplit]
      _ ≤ ‖K (ϕ_δ - S.forwardMap η) + K (S.firstBorn η)‖ + ‖K (S.nonlinearPart η)‖ :=
          norm_add_le _ _
      _ ≤ (‖K (ϕ_δ - S.forwardMap η)‖ + ‖K (S.firstBorn η)‖) + ‖K (S.nonlinearPart η)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ B₁ := by dsimp only [B₁]; linarith
  have hϕa : ‖K ϕ_δ‖ ≤ a := hKϕ.trans hB₁a
  have hϕρa : ‖K (((ρ⁻¹ : ℝ) : ℂ) • ϕ_δ)‖ ≤ a := by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
    exact mul_le_mul_of_nonneg_left hKϕ (inv_nonneg.mpr hρ0.le)
  have hϕδ : ‖S.G‖ * ‖K ϕ_δ‖ < ρ * sharpDataRadius r := by
    have h := mul_le_mul_of_nonneg_left hKϕ (norm_nonneg S.G)
    have hρx2 : 0 < ρ * sharpDataRadius r := mul_pos hρ0 hx_pos
    calc ‖S.G‖ * ‖K ϕ_δ‖ ≤ ‖S.G‖ * B₁ := h
      _ < ρ / 2 * sharpDataRadius r := hGB₁
      _ ≤ ρ * sharpDataRadius r := by linarith
  obtain ⟨hL, hbd⟩ := norm_invBornPartialSum_sub_le_of_approxInverse S hκ hρ0 hρ1 K hK
    hη_crit hnoise hϕδ (optimalTruncOrder ρ δ)
  have hWsum := (hWb K ϕ_δ hK hϕa).2.2
  have hWsc := (hWb K (((ρ⁻¹ : ℝ) : ℂ) • ϕ_δ) hK hϕρa).2.1
  set R := max ‖S.invBornSum K ϕ_δ‖ ‖η‖
  set L := c⁻¹ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
  have hRle : R ≤ Ru := max_le_max hWsum le_rfl
  have hLle : L ≤ Lu :=
    invBorn_contraction_mono S hκ (le_trans (norm_nonneg _) (le_max_right _ _)) hRle hgRu1
  have hinv : (1 - L)⁻¹ ≤ (1 - Lu)⁻¹ := inv_anti₀ h1mLu (by linarith)
  have hρN : ρ ^ (optimalTruncOrder ρ δ + 1) ≤ δ :=
    pow_optimalTruncOrder_succ_le hρ0 hρ1 hδ0 hδ1
  have t1 : (1 - L)⁻¹ * ‖K.comp S.firstBorn - ContinuousLinearMap.id ℂ E‖ * ‖η‖ ≤
      (1 - Lu)⁻¹ * δ * ‖η‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hinv hbias (norm_nonneg _) (inv_nonneg.mpr h1mLu.le)) (norm_nonneg _)
  have t2 : (1 - L)⁻¹ * c⁻¹ * δ ≤ (1 - Lu)⁻¹ * c⁻¹ * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv hκ) hδ0.le
  have t3 : ρ ^ (optimalTruncOrder ρ δ + 1) *
      ∑' n : ℕ, ‖S.invBornTerm K (((ρ⁻¹ : ℝ) : ℂ) • ϕ_δ) n‖ ≤ δ * W :=
    mul_le_mul hρN hWsc (tsum_nonneg fun _ => norm_nonneg _) hδ0.le
  refine hbd.trans ((add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_))
  ring

end TikhonovBorn

/-! ### Section 4: FUP-gapped 3D outgoing Helmholtz specialization -/

section ConcreteHelmholtz3DTikhonov

/-- **Coercivity of the single-view 3D Helmholtz first-Born operator.** If `‖P_X P_Y‖ ≤ α < 1`,
then `(1 - α) ‖η‖ ≤ ‖K₁ η‖` for every `X`-supported contrast `η`. -/
theorem helmholtz3D_firstBorn_coercive (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα1 : α < 1)
    (η : SupportedL2 X hX) :
    (1 - α) * ‖η‖ ≤ ‖(helmholtz3DSystem k θ hX hY hR hXsub).firstBorn η‖ := by
  have h := fup_superResolution_stability X Y hX hY hnorm hα1 η
  change (1 - α) * ‖η‖ ≤ ‖helmholtzMaskedMeasBilin k θ hX hY η (incidentPlaneWave k θ X)‖
  rwa [helmholtzMaskedMeasBilin_incidentPlaneWave]

/-- **Single-view 3D Helmholtz Tikhonov-regularized optimal-rate recovery.** If `‖P_X P_Y‖ ≤ α < 1`
and `k² √(R / (2π)) ‖η‖₂ < (ρ / 8) · sharpDataRadius ((1 - α)⁻¹)`, the closed-form Inverse Born
Series preconditioned by `K_{(1 - α)² δ}` with `N(δ) = ⌈log δ / log ρ⌉` terms achieves the optimal
`O(δ)` rate on all noisy datasets `‖ϕ_δ - S.forwardMap η‖ ≤ δ`. -/
theorem helmholtz3D_tikhonovBorn_optimal_rate (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα1 : α < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : SupportedL2 X hX}
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 8) * sharpDataRadius ((1 - α)⁻¹)) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : L2R 3), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
        ‖invBornPartialSum S (tikhonovInverse S.firstBorn ((1 - α) ^ 2 * δ)) ϕ_δ
            (optimalTruncOrder ρ δ) - η‖ ≤ C_opt * δ := by
  dsimp only
  set S := helmholtz3DSystem k θ hX hY hR hXsub
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hcoer : ∀ x : SupportedL2 X hX, (1 - α) * ‖x‖ ≤ ‖S.firstBorn x‖ :=
    helmholtz3D_firstBorn_coercive k θ hX hY hR hXsub hnorm hα1
  have hG_le : ‖S.G‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_helmholtzMaskedMeasBilin_le_one k θ hX hY
  have hu_le : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have hr_le : (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖ ≤ (1 - α)⁻¹ := by
    have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 := by
      calc ‖S.M‖ * ‖S.u₀‖ ≤ 1 * 1 := mul_le_mul hM_le hu_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖ = (1 - α)⁻¹ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ (1 - α)⁻¹ * 1 := mul_le_mul_of_nonneg_left hMu (inv_nonneg.mpr h1α.le)
      _ = (1 - α)⁻¹ := mul_one _
  have hη_sys : ‖S.G‖ * ‖η‖ < (ρ / 8) * sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) := by
    calc ‖S.G‖ * ‖η‖
        ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
          mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)
      _ < (ρ / 8) * sharpDataRadius ((1 - α)⁻¹) := hη
      _ ≤ (ρ / 8) * sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) :=
          mul_le_mul_of_nonneg_left (sharpDataRadius_anti (by positivity) hr_le) (by positivity)
  exact exists_optimal_linear_rate_tikhonovBorn S h1α hcoer hρ0 hρ1 hη_sys

/-- **Pillar #6B Cohen FUP + 3D Helmholtz Tikhonov-Regularized Optimal-Rate Theorem.** Cohen's FUP
yields the spectral gap `‖P_X P_Y‖ ≤ C h^β < 1`, hence the first-Born coercivity constant
`c = 1 - C h^β > 0`; with the Tikhonov parameter `λ(δ) = (1 - C h^β)² δ` the closed-form
regularized Inverse Born Series achieves the optimal `O(δ)` noise rate. -/
theorem helmholtz3D_fup_tikhonovBorn_optimal_rate (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R3) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        0 < 1 - C * h ^ β ∧
        (∀ η : SupportedL2 X hX,
          (1 - C * h ^ β) * ‖η‖ ≤ ‖spectralProj Yᶜ hY.compl (η : L2R 3)‖) ∧
        ∀ (k : ℝ) (θ : R3) {ρ : ℝ}, 0 < ρ → ρ < 1 →
          ∀ (η : SupportedL2 X hX),
            k ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖η‖ <
              (ρ / 8) * sharpDataRadius ((1 - C * h ^ β)⁻¹) →
            let S := helmholtz3DSystem k θ hX hY (Real.sqrt_pos.mpr (by norm_num))
              (cube_subset_closedBall_sqrt3 hXcube)
            ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
              ∀ (δ : ℝ) (ϕ_δ : L2R 3), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
                ‖invBornPartialSum S
                    (tikhonovInverse S.firstBorn ((1 - C * h ^ β) ^ 2 * δ))
                    ϕ_δ (optimalTruncOrder ρ δ) - η‖ ≤ C_opt * δ := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh_lt⟩ := hFUP h X Y hX hY hh hXcube hXpor hYcube hYpor
  refine ⟨sub_pos.mpr hCh_lt, fun η => fup_superResolution_stability X Y hX hY hnorm hCh_lt η,
    fun k θ {ρ} hρ0 hρ1 η hη => ?_⟩
  exact helmholtz3D_tikhonovBorn_optimal_rate k θ hX hY (Real.sqrt_pos.mpr (by norm_num))
    (cube_subset_closedBall_sqrt3 hXcube) hnorm hCh_lt hρ0 hρ1 hη

end ConcreteHelmholtz3DTikhonov

end MathlibExt.Analysis.Scattering.RegularizedTikhonovBornInversion
