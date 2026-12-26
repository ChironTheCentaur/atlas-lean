/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Set Metric LineDeriv
open scoped ENNReal NNReal SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D

/-! Statement freeze and axiom audit for UnboundedMagneticA1Final3D. -/

/-- `lintegral_rot_sphere`, as stated. -/
example (f : sphere (0 : R3) 1 → ℝ≥0∞) (hf : Measurable f) {ξ : R3}
    (hξ : ‖ξ‖ = 1) :
    ∫⁻ U, f ⟨rotU U ξ, by simp [hξ]⟩ ∂rotRho = (sph univ)⁻¹ * ∫⁻ ω, f ω ∂sph := by
  apply lintegral_rot_sphere <;> assumption

/-- `frameDir_rotHabFrame_neg`, as stated. -/
example (U : Rot) :
    frameDir (rotHabFrame U).neg = ⟨rotU U (-bv 0), by simp [norm_bv]⟩ := by
  apply frameDir_rotHabFrame_neg <;> assumption

/-- `lintegral_rot_frameDir`, as stated. -/
example (f : sphere (0 : R3) 1 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ U, f (frameDir (rotHabFrame U)) ∂rotRho = (sph univ)⁻¹ * ∫⁻ ω, f ω ∂sph) ∧
      ∫⁻ U, f (frameDir (rotHabFrame U).neg) ∂rotRho = (sph univ)⁻¹ * ∫⁻ ω, f ω ∂sph := by
  apply lintegral_rot_frameDir <;> assumption

/-- `measurable_frameDir_rot`, as stated. -/
example : Measurable fun U : Rot => frameDir (rotHabFrame U) := by
  apply measurable_frameDir_rot <;> assumption

/-- `measurable_frameDir_rot_neg`, as stated. -/
example : Measurable fun U : Rot => frameDir (rotHabFrame U).neg := by
  apply measurable_frameDir_rot_neg <;> assumption

/-- `sq_le_ofReal_sq`, as stated. -/
example {X : ℝ≥0∞} {e : ℝ} (h : X ≤ ENNReal.ofReal e) :
    X ^ 2 ≤ ENNReal.ofReal (e ^ 2) := by
  apply sq_le_ofReal_sq <;> assumption

/-- `enorm_add_sq_le`, as stated. -/
example (x y : ℂ) : ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  apply enorm_add_sq_le <;> assumption

/-- `habMagSrcSmallLoc_of_split`, as stated. -/
example {τ : ℝ} {F : HabFrame} {P : MagPot} (hP : MagIntCoeff P)
    {a θ : 𝓢(R3, ℂ)} {SA Sq : ℝ≥0∞}
    (hA : ∀ w : 𝓢(R3, ℂ), ‖srcA τ F P a (schwartzMul θ w)‖ₑ ^ 2 ≤ SA * habX τ F (1 / 2) w)
    (hQ : ∀ w : 𝓢(R3, ℂ), ‖srcQ P a (schwartzMul θ w)‖ₑ ≤ Sq * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) :
    HabMagSrcSmallLoc τ F hP a θ (2 * SA + 2 * Sq ^ 2) := by
  apply habMagSrcSmallLoc_of_split <;> assumption

/-- `slobNorm_jDot_le`, as stated. -/
example (U : Rot) {H : Fin 3 → R3 → ℂ} (hH : ∀ j, Measurable (H j)) (t : ℝ) :
    slobNorm t (jDot U H) ≤ (1 + 9 ^ (1 / 3 : ℝ)) * (2 * ∑ j, slobNorm t (H j)) := by
  apply slobNorm_jDot_le <;> assumption

/-- `eLpNorm_jDot_le`, as stated. -/
example (U : Rot) (H : Fin 3 → R3 → ℂ) :
    eLpNorm (jDot U H) 3 μB ≤ 2 * ∑ j, eLpNorm (H j) 3 volume := by
  apply eLpNorm_jDot_le <;> assumption

/-- `integral_norm_le_of_lintegral`, as stated. -/
example {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    {E : ℝ} (hE : 0 ≤ E) (h : ∫⁻ x, ‖f x‖ₑ ≤ ENNReal.ofReal E) : ∫ x, ‖f x‖ ≤ E := by
  apply integral_norm_le_of_lintegral <;> assumption

/-- `lintegral_mul3_le_362`, as stated. -/
example {μ : Measure R3} {f g h : R3 → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ ≤ eLpNorm f 3 μ * eLpNorm g 6 μ * eLpNorm h 2 μ := by
  apply lintegral_mul3_le_362 <;> assumption

/-- `lintegral_mul3_le_3266`, as stated. -/
example {μ : Measure R3} {f g h : R3 → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ ≤
      eLpNorm f (3 / 2) μ * eLpNorm g 6 μ * eLpNorm h 6 μ := by
  apply lintegral_mul3_le_3266 <;> assumption

/-- `eNorm_sub_le_add`, as stated. -/
example (a b : ℂ) : ‖a - b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := by
  apply eNorm_sub_le_add <;> assumption

/-- `eNorm_stepZeroIntegrand_le`, as stated. -/
example (P₁ P₂ : MagPot) (u₁ u₂ : R3 → ℂ) (G₁ G₂ : Fin 3 → R3 → ℂ)
    (x : R3) :
    ‖stepZeroIntegrand P₁ P₂ u₁ G₁ u₂ G₂ x‖ₑ ≤
      ((∑ j, ‖(P₁.A j x : ℂ) - P₂.A j x‖ₑ * ‖u₁ x‖ₑ * ‖G₂ j x‖ₑ) +
        (∑ j, ‖(P₁.A j x : ℂ) - P₂.A j x‖ₑ * ‖u₂ x‖ₑ * ‖G₁ j x‖ₑ)) +
      (∑ j, ‖(P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2‖ₑ * ‖u₁ x‖ₑ * ‖u₂ x‖ₑ) +
      ‖P₁.g0 x - P₂.g0 x‖ₑ * ‖u₁ x‖ₑ * ‖u₂ x‖ₑ +
      ((∑ j, ‖P₁.g j x - P₂.g j x‖ₑ * ‖u₂ x‖ₑ * ‖G₁ j x‖ₑ) +
        (∑ j, ‖P₁.g j x - P₂.g j x‖ₑ * ‖u₁ x‖ₑ * ‖G₂ j x‖ₑ)) := by
  apply eNorm_stepZeroIntegrand_le <;> assumption

/-- `eNorm_integral_stepZero_le_holder`, as stated. -/
example {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1) (a₁ a₂ : 𝓢(R3, ℂ)) {N₁ N₂ : ℝ≥0∞}
    (h₁ : eLpNorm (⇑a₁) 6 μB ≤ N₁) (h₁' : ∀ j, eLpNorm (sGrad a₁ j) 2 μB ≤ N₁)
    (h₂ : eLpNorm (⇑a₂) 6 μB ≤ N₂) (h₂' : ∀ j, eLpNorm (sGrad a₂ j) 2 μB ≤ N₂) :
    ‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x‖ₑ ≤
      stepZeroHDat P₁ P₂ * (N₁ * N₂) := by
  apply eNorm_integral_stepZero_le_holder <;> assumption

/-- `habGoodFrame_of_A2`, as stated. -/
example {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) {θ : 𝓢(R3, ℂ)} {ψ : R3 → ℂ} {N τ : ℝ} {U : Rot}
    {r SA M K Rb Sq ε₀ εj ε E : ℝ} (hSA : 0 ≤ SA) (hSq : 0 ≤ Sq) (hM : 0 ≤ M)
    (hA2 : HabA2Frame P₁ P₂ θ ψ N τ U r SA M K Rb)
    (hQ₁ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rb, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P₁ a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ))
    (hQ₂ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rb, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P₂.negA a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ (rotHabFrame U).neg (1 / 2) w ^ (1 / 2 : ℝ))
    (h0 : HabStepZeroSmall τ (rotHabFrame U) P₁ P₂ (ENNReal.ofReal (ε₀ ^ 2)))
    (hj : HabStepZeroSmall τ (rotHabFrame U) (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (εj ^ 2)))
    (hb₁ : HabMagBilinSmall τ (rotHabFrame U) P₁ (ENNReal.ofReal (ε ^ 2)))
    (hb₂ : HabMagBilinSmall τ (rotHabFrame U).neg P₂.negA (ENNReal.ofReal (ε ^ 2)))
    (hR : R₀ < 1) (hD : stepZeroHDat P₁ P₂ ≠ ⊤)
    (hE : ∫ x, ‖jDot U (potDiff P₁ P₂) x - (ψ x * ∑ j, rotFrameZ U j *
        ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
      ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ))‖ ≤ E) :
    HabGoodFrame hP₁ hP₂ θ τ U r ε₀ εj ε (Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2)) M K
      (stepZeroHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal E := by
  apply habGoodFrame_of_A2 <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.lintegral_rot_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_rot_sphere

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.frameDir_rotHabFrame_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameDir_rotHabFrame_neg

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.lintegral_rot_frameDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_rot_frameDir

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.measurable_frameDir_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_frameDir_rot

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.measurable_frameDir_rot_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_frameDir_rot_neg

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.sq_le_ofReal_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_le_ofReal_sq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.enorm_add_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_add_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.habMagSrcSmallLoc_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habMagSrcSmallLoc_of_split

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.slobNorm_jDot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobNorm_jDot_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.eLpNorm_jDot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_jDot_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.integral_norm_le_of_lintegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_le_of_lintegral

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.lintegral_mul3_le_362' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_mul3_le_362

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.lintegral_mul3_le_3266' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_mul3_le_3266

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.eNorm_sub_le_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eNorm_sub_le_add

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.eNorm_stepZeroIntegrand_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eNorm_stepZeroIntegrand_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.eNorm_integral_stepZero_le_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eNorm_integral_stepZero_le_holder

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D.habGoodFrame_of_A2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGoodFrame_of_A2

