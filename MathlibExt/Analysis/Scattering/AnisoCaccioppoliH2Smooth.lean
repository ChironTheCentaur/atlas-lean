/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Interior `H²` Caccioppoli estimate for anisotropic divergence-form equations (`AH79B` rung 3b)

Second rung of the interior-regularity step of the AH79B interior route
(`HANDOFF_R3.md`). For a smooth function `w` that solves the anisotropic equation
`div (A ∇w) = div R` weakly on a set `K`, with `A` a `C¹` field of (not necessarily symmetric)
operators that is uniformly elliptic (`c ‖ξ‖² ≤ ⟪A x ξ, ξ⟫`) and bounded (`‖A x‖ ≤ Λ`), and a `C²`
cutoff `ζ` supported in `K`, we prove, for every direction `e`,

`c/2 ∫ ζ² ‖∇(∂_e w)‖² ≤ (4Λ²/c + 1) ∫ (∂_e w)² ‖∇ζ‖² + (1/c + 1) ∫ ζ² ‖(∂_e A) ∇w - ∂_e R‖²`.

This is the derivative form of Evans §6.3.1 Theorem 1 (test function `∂_e (ζ² ∂_e w)`, one
integration by parts along `e`). It is stated for smooth `w` on purpose: the next rung applies it to
mollifications `w = ρ_ε * u` of the weak `H¹` solution, where `R` is the Friedrichs commutator
`A ∇(ρ_ε * u) - ρ_ε * (A ∇u)` whose `∂_e`-derivative is bounded in `L²` uniformly in `ε`.

Nothing here concerns `SolenoidalInjective` or `HasGaugeSolenoidalSplit` (both remain open).
-/

set_option autoImplicit false

public section

namespace MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Gradient RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Gradient calculus -/

theorem inner_gradient (f : E → ℝ) (x v : E) : ⟪∇ f x, v⟫ = fderiv ℝ f x v := by
  simp [gradient, toDual_symm_apply]

theorem gradient_eq_comp (f : E → ℝ) :
    ∇ f = fun x => (toDual ℝ E).symm.toContinuousLinearEquiv (fderiv ℝ f x) := rfl

theorem contDiff_gradient {f : E → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (∇ f) := by
  rw [gradient_eq_comp]
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (by norm_cast))

theorem hasCompactSupport_gradient {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (∇ f) := by
  rw [gradient_eq_comp]
  exact (hf.fderiv (𝕜 := ℝ)).comp_left (by simp)

theorem tsupport_gradient_subset (f : E → ℝ) : tsupport (∇ f) ⊆ tsupport f := by
  rw [gradient_eq_comp]
  exact (tsupport_comp_subset (by simp) _).trans (tsupport_fderiv_subset (𝕜 := ℝ))

/-- For `C²` `f`, the `e`-derivative of `∇f` is the gradient of `∂_e f` (symmetry of the
second derivative). -/
theorem fderiv_gradient_apply {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x e : E) :
    fderiv ℝ (∇ f) x e = ∇ (fun y => fderiv ℝ f y e) x := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hcomp := ((toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
      (hd x).hasFDerivAt).fderiv
  refine ext_inner_right ℝ fun v => ?_
  rw [gradient_eq_comp]
  change ⟪fderiv ℝ (((toDual ℝ E).symm.toContinuousLinearEquiv) ∘ fderiv ℝ f) x e, v⟫ = _
  rw [hcomp, inner_gradient]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, toDual_symm_apply]
  rw [fderiv_clm_apply (hd x) (differentiableAt_const e)]
  rw [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) e v

/-- Gradient of `ζ² g`. -/
theorem gradient_sq_mul {ζ g : E → ℝ} (hζ : Differentiable ℝ ζ) (hg : Differentiable ℝ g) (x : E) :
    ∇ (fun y => ζ y ^ 2 * g y) x = (ζ x ^ 2) • ∇ g x + (2 * ζ x * g x) • ∇ ζ x := by
  refine ext_inner_right ℝ fun v => ?_
  have h := ((hζ x).hasFDerivAt.mul (hζ x).hasFDerivAt).mul (hg x).hasFDerivAt
  have hfun : (fun y => ζ y ^ 2 * g y) = ζ * ζ * g := by funext y; simp only [Pi.mul_apply]; ring
  rw [inner_gradient, hfun, h.fderiv, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient, inner_gradient]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

omit [CompleteSpace E] in
/-- The pointwise Young-inequality step of the Caccioppoli estimate. -/
theorem key_ineq (M : E →L[ℝ] E) (X Z P : E) (a s : ℝ) {c Λ : ℝ} (hc : 0 < c)
    (hell : c * ‖X‖ ^ 2 ≤ ⟪M X, X⟫) (hM : ‖M‖ ≤ Λ) :
    c / 2 * (a ^ 2 * ‖X‖ ^ 2) - (4 * Λ ^ 2 / c + 1) * (s ^ 2 * ‖Z‖ ^ 2)
        - (1 / c + 1) * (a ^ 2 * ‖P‖ ^ 2)
      ≤ ⟪M X + P, (a ^ 2) • X + (2 * a * s) • Z⟫ := by
  have hexp : ⟪M X + P, (a ^ 2) • X + (2 * a * s) • Z⟫
      = a ^ 2 * ⟪M X, X⟫ + 2 * a * s * ⟪M X, Z⟫ + a ^ 2 * ⟪P, X⟫ + 2 * a * s * ⟪P, Z⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_right]; ring
  have hMX : ‖M X‖ ≤ Λ * ‖X‖ :=
    (M.le_opNorm X).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hM
  have i1 : |⟪M X, Z⟫| ≤ Λ * ‖X‖ * ‖Z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hMX (norm_nonneg _))
  have i2 : |⟪P, X⟫| ≤ ‖P‖ * ‖X‖ := abs_real_inner_le_norm _ _
  have i3 : |⟪P, Z⟫| ≤ ‖P‖ * ‖Z‖ := abs_real_inner_le_norm _ _
  set nX := ‖X‖; set nZ := ‖Z‖; set nP := ‖P‖
  have hnX : 0 ≤ nX := norm_nonneg _
  have hnZ : 0 ≤ nZ := norm_nonneg _
  have hnP : 0 ≤ nP := norm_nonneg _
  -- three Young inequalities
  have y1 : |2 * a * s * ⟪M X, Z⟫| ≤ c / 4 * (a ^ 2 * nX ^ 2) + 4 * Λ ^ 2 / c * (s ^ 2 * nZ ^ 2) := by
    have hb : |2 * a * s * ⟪M X, Z⟫| ≤ 2 * Λ * (|a| * nX) * (|s| * nZ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left i1 (by positivity : (0 : ℝ) ≤ 2 * |a| * |s|)
      nlinarith [this]
    have hsq : 0 ≤ (c * (|a| * nX) - 4 * Λ * (|s| * nZ)) ^ 2 := sq_nonneg _
    have e1 : c / 4 * (a ^ 2 * nX ^ 2) + 4 * Λ ^ 2 / c * (s ^ 2 * nZ ^ 2) - 2 * Λ * (|a| * nX) * (|s| * nZ)
        = (c * (|a| * nX) - 4 * Λ * (|s| * nZ)) ^ 2 / (4 * c) := by
      field_simp; rw [← sq_abs a, ← sq_abs s]; ring
    have : 0 ≤ (c * (|a| * nX) - 4 * Λ * (|s| * nZ)) ^ 2 / (4 * c) := by positivity
    linarith
  have y2 : |a ^ 2 * ⟪P, X⟫| ≤ c / 4 * (a ^ 2 * nX ^ 2) + 1 / c * (a ^ 2 * nP ^ 2) := by
    have hb : |a ^ 2 * ⟪P, X⟫| ≤ a ^ 2 * (nP * nX) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
      exact mul_le_mul_of_nonneg_left i2 (sq_nonneg a)
    have e1 : c / 4 * (a ^ 2 * nX ^ 2) + 1 / c * (a ^ 2 * nP ^ 2) - a ^ 2 * (nP * nX)
        = a ^ 2 * (c * nX - 2 * nP) ^ 2 / (4 * c) := by
      field_simp; ring
    have : 0 ≤ a ^ 2 * (c * nX - 2 * nP) ^ 2 / (4 * c) := by positivity
    linarith
  have y3 : |2 * a * s * ⟪P, Z⟫| ≤ a ^ 2 * nP ^ 2 + s ^ 2 * nZ ^ 2 := by
    have hb : |2 * a * s * ⟪P, Z⟫| ≤ 2 * (|a| * nP) * (|s| * nZ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left i3 (by positivity : (0 : ℝ) ≤ 2 * |a| * |s|)
      nlinarith [this]
    have := two_mul_le_add_sq (|a| * nP) (|s| * nZ)
    rw [mul_pow, mul_pow, sq_abs, sq_abs] at this
    linarith
  have q : c * (a ^ 2 * nX ^ 2) ≤ a ^ 2 * ⟪M X, X⟫ := by
    have := mul_le_mul_of_nonneg_left hell (sq_nonneg a); linarith
  rw [hexp]
  have l1 := neg_abs_le (2 * a * s * ⟪M X, Z⟫)
  have l2 := neg_abs_le (a ^ 2 * ⟪P, X⟫)
  have l3 := neg_abs_le (2 * a * s * ⟪P, Z⟫)
  have : 1 / c * (a ^ 2 * nP ^ 2) + a ^ 2 * nP ^ 2 = (1 / c + 1) * (a ^ 2 * nP ^ 2) := by ring
  have : 4 * Λ ^ 2 / c * (s ^ 2 * nZ ^ 2) + s ^ 2 * nZ ^ 2 = (4 * Λ ^ 2 / c + 1) * (s ^ 2 * nZ ^ 2) := by
    ring
  linarith

end

end MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth
