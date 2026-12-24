/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12SourceOps3D

/-!
# The realised solutions of the partial-inverse method (RC1 rung 1c, part 3)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7: for compatible weights the
functions `w₁ = e^{τa·x}(ℰ_a g - 𝒜 z₁)` are `H¹` solutions of the conjugated equation.

* `hasFDerivAt_planeFun`: the superposition `φ_g(x) = ∫ e^{i⟪k(θ), x⟫} g(θ) dν` of plane waves
  with bounded measurable frequencies is differentiable, with
  `∂_v φ_g(x) = ∫ i⟪k(θ), v⟫ e^{i⟪k(θ), x⟫} g(θ) dν` (`fderiv_planeFun_apply`), so the kernel
  operator `extDOp` is the derivative of `extOp` (`coeFn_extDOp_eq`).

## Status

PARTIAL (RC1 rung 1c, part 3a). Not yet done: the realisation of `w₁` as `H1Box3` real and
imaginary parts solving `IsConjSol`, and the pairing hypothesis `hpair` of
`W12CompressionAlgebra.compression_eq`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12RealiseSol3D

open MeasureTheory Real
open scoped ENNReal InnerProductSpace

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: superpositions of plane waves are differentiable -/

section Plane

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- `φ_g(x) = ∫ e^{i⟪k(θ), x⟫} g(θ) dν`. -/
def planeFun (k : Θ → R3) (ν : Measure Θ) (g : Θ → ℂ) (x : R3) : ℂ :=
  ∫ θ, Complex.exp (Complex.I * (inner ℝ (k θ) x : ℝ)) * g θ ∂ν

/-- The derivative integrand `x ↦ i e^{i⟪k, x⟫} g ⟪k, ·⟫`. -/
def planeDerInt (k : Θ → R3) (g : Θ → ℂ) (x : R3) (θ : Θ) : R3 →L[ℝ] ℂ :=
  (Complex.I * Complex.exp (Complex.I * (inner ℝ (k θ) x : ℝ)) * g θ) •
    (Complex.ofRealCLM.comp (innerSL ℝ (k θ)))

theorem hasFDerivAt_plane_single (k : R3) (c : ℂ) (x : R3) :
    HasFDerivAt (fun y : R3 => Complex.exp (Complex.I * (inner ℝ k y : ℝ)) * c)
      ((Complex.I * Complex.exp (Complex.I * (inner ℝ k x : ℝ)) * c) •
        (Complex.ofRealCLM.comp (innerSL ℝ k))) x := by
  have h1 : HasFDerivAt (fun y : R3 => ((inner ℝ k y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ k)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ k).hasFDerivAt
  have h2 := ((h1.const_mul Complex.I).cexp).mul_const c
  convert h2 using 1
  ext v
  simp [smul_eq_mul]
  ring

omit [MeasurableSpace Θ] in
theorem norm_planeDerInt_le (k : Θ → R3) (g : Θ → ℂ) (x : R3) (θ : Θ) :
    ‖planeDerInt k g x θ‖ ≤ ‖k θ‖ * ‖g θ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [planeDerInt, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real]
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖g θ‖ * ‖inner ℝ (k θ) v‖ ≤ ‖g θ‖ * (‖k θ‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖k θ‖ * ‖g θ‖ * ‖v‖ := by ring

variable {k : Θ → R3} {Kb : ℝ}

omit [IsProbabilityMeasure ν] in
theorem aestronglyMeasurable_planeDerInt (hk : Measurable k) (g : Lp ℂ 2 ν) (x : R3) :
    AEStronglyMeasurable (planeDerInt k g x) ν := by
  have hkm : AEStronglyMeasurable (fun θ => Complex.ofRealCLM.comp (innerSL ℝ (k θ))) ν :=
    ((ContinuousLinearMap.compL ℝ R3 ℝ ℂ Complex.ofRealCLM).continuous.comp
      (innerSL ℝ (E := R3)).continuous).comp_aestronglyMeasurable hk.aestronglyMeasurable
  have hc : AEStronglyMeasurable
      (fun θ => Complex.I * Complex.exp (Complex.I * (inner ℝ (k θ) x : ℝ)) * g θ) ν :=
    ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))).comp_aestronglyMeasurable
      hk.aestronglyMeasurable).mul (Lp.aestronglyMeasurable g)
  exact hc.smul hkm

omit [IsProbabilityMeasure ν] in
theorem aestronglyMeasurable_plane (hk : Measurable k) (g : Lp ℂ 2 ν) (x : R3) :
    AEStronglyMeasurable (fun θ => Complex.exp (Complex.I * (inner ℝ (k θ) x : ℝ)) * g θ) ν :=
  ((Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).comp_aestronglyMeasurable
    hk.aestronglyMeasurable).mul (Lp.aestronglyMeasurable g)

theorem integrable_plane (hk : Measurable k) (g : Lp ℂ 2 ν) (x : R3) :
    Integrable (fun θ => Complex.exp (Complex.I * (inner ℝ (k θ) x : ℝ)) * g θ) ν :=
  (integrable_of_L2 g).norm.mono' (aestronglyMeasurable_plane hk g x)
    (Filter.Eventually.of_forall fun θ => by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])

theorem integrable_planeDerInt (hk : Measurable k) (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (g : Lp ℂ 2 ν)
    (x : R3) : Integrable (planeDerInt k g x) ν :=
  ((integrable_of_L2 g).norm.const_mul Kb).mono' (aestronglyMeasurable_planeDerInt hk g x)
    (Filter.Eventually.of_forall fun θ => (norm_planeDerInt_le k g x θ).trans
      (mul_le_mul_of_nonneg_right (hKb θ) (norm_nonneg _)))

/-- **`φ_g` is differentiable**, with derivative `∫ i e^{i⟪k, x⟫} g ⟪k, ·⟫ dν`. -/
theorem hasFDerivAt_planeFun (hk : Measurable k) (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (g : Lp ℂ 2 ν)
    (x : R3) :
    HasFDerivAt (planeFun k ν g) (∫ θ, planeDerInt k g x θ ∂ν) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun θ => Kb * ‖g θ‖)
    Filter.univ_mem (Filter.Eventually.of_forall fun y => aestronglyMeasurable_plane hk g y)
    (integrable_plane hk g x) (aestronglyMeasurable_planeDerInt hk g x)
    (Filter.Eventually.of_forall fun θ y _ => (norm_planeDerInt_le k g y θ).trans
      (mul_le_mul_of_nonneg_right (hKb θ) (norm_nonneg _)))
    ((integrable_of_L2 g).norm.const_mul Kb)
    (Filter.Eventually.of_forall fun θ y _ => hasFDerivAt_plane_single (k θ) (g θ) y)

/-- `∂_v φ_g(x) = ∫ i⟪k(θ), v⟫ e^{i⟪k(θ), x⟫} g(θ) dν`. -/
theorem fderiv_planeFun_apply (hk : Measurable k) (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (g : Lp ℂ 2 ν)
    (x v : R3) :
    fderiv ℝ (planeFun k ν g) x v =
      ∫ θ, Complex.I * (inner ℝ (k θ) v : ℝ) *
        Complex.exp (Complex.I * (inner ℝ (k θ) x : ℝ)) * g θ ∂ν := by
  rw [(hasFDerivAt_planeFun hk hKb g x).fderiv,
    ContinuousLinearMap.integral_apply (integrable_planeDerInt hk hKb g x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [planeDerInt, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  ring

end Plane

/-! ## Section 2: `extOp`, `extDOp` are `χ φ_g`, `χ ∂_v φ_g` -/

section Ext

theorem norm_circleFreq_le (τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (θ : ℝ) :
    ‖circleFreq τ F e3 θ‖ ≤ 3 * |τ| := by
  have h := norm_inner_circleFreq_le τ F he3 (circleFreq τ F e3 θ) θ
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  by_cases h0 : ‖circleFreq τ F e3 θ‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖circleFreq τ F e3 θ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- `extOp g = χ φ_g` a.e. -/
theorem coeFn_extOp_eq {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (τ : ℝ)
    (F : HabFrame) (e3 : R3) (g : Weights) :
    (extOp hχ hχc τ F e3 g : R3 → ℂ) =ᵐ[volume]
      fun x => χ x * planeFun (circleFreq τ F e3) circleMeasure g x := by
  filter_upwards [coeFn_extOp hχ hχc τ F e3 g] with x hx
  rw [hx, planeFun, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  ring

/-- **`extDOp v g = χ ∂_v φ_g` a.e.**: the kernel operator is the derivative of the extension. -/
theorem coeFn_extDOp_eq {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (τ : ℝ)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (v : R3) (g : Weights) :
    (extDOp hχ hχc τ F he3 v g : R3 → ℂ) =ᵐ[volume]
      fun x => χ x * fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x v := by
  filter_upwards [coeFn_extDOp hχ hχc τ F he3 v g] with x hx
  rw [hx, fderiv_planeFun_apply (continuous_circleFreq τ F e3).measurable
    (norm_circleFreq_le τ F he3) g x v, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  ring

end Ext

end MathlibExt.Analysis.Scattering.W12RealiseSol3D
