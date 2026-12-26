/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Set Metric LineDeriv
open scoped ENNReal NNReal SchwartzMap ComplexConjugate FourierTransform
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
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MeasureTheory
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D

/-! Statement freeze and axiom audit for UnboundedMagneticA1RateNoSq3D. -/

/-- `eLpNorm_a2Sq_le`, as stated. -/
example {P₁ P₂ : MagPot} {r M : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    (h₁ : ∀ j, eLpNorm (fun x => (P₁.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤ ENNReal.ofReal M)
    (h₂ : ∀ j, eLpNorm (fun x => (P₂.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤ ENNReal.ofReal M) :
    eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (6 * M ^ 2) := by
  apply eLpNorm_a2Sq_le <;> assumption

/-- `habStep2Bound_rate_a2`, as stated. -/
example {s : ℝ} (h2 : 1 / 3 < s) (hs1 : s ≤ 1) {R₀ : ℝ} (hR₀ : R₀ < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {t : ℝ}, 0 < t → t < 1 →
    ∀ {r : ℝ}, 3 / 2 < r → r < 3 → t < 2 - 3 / r → ∀ {Mc : ℝ}, 0 ≤ Mc →
    ∃ C₁ C₂ c₀ c₁ T₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 1 ≤ T₀ ∧
      ∀ {P₁ P₂ : MagPot} (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
        (hAs₁ : ∀ j x, 1 / 2 < ‖x‖ → P₁.A j x = 0) (hAs₂ : ∀ j x, 1 / 2 < ‖x‖ → P₂.A j x = 0)
        (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
        (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
        {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
        (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
        (hψb : ∀ x, ‖ψ x‖ ≤ 1)
        (hAm₁ : ∀ j, Measurable (P₁.A j)) (hAm₂ : ∀ j, Measurable (P₂.A j))
        {rq Rq : ℝ} (hd₁ : HabAqData 1 P₁.g0 P₁.g) (hd₂ : HabAqData 1 P₂.g0 P₂.g)
        (hrR : rq < Rq) (hRq : Rq ≤ 2)
        (hv0₁ : ∀ x, rq < ‖x‖ → P₁.g0 x = 0) (hv₁ : ∀ j x, rq < ‖x‖ → P₁.g j x = 0)
        (hv0₂ : ∀ x, rq < ‖x‖ → P₂.g0 x = 0) (hv₂ : ∀ j x, rq < ‖x‖ → P₂.g j x = 0)
        (hN : HabRateNorms s t Mc P₁ P₂)
        (hGm₁ : Measurable P₁.g0) (hgm₁ : ∀ j, Measurable (P₁.g j))
        (hGm₂ : Measurable P₂.g0) (hgm₂ : ∀ j, Measurable (P₂.g j))
        (hAr₁ : ∀ j, eLpNorm (fun x => (P₁.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
          ENNReal.ofReal Mc)
        (hAr₂ : ∀ j, eLpNorm (fun x => (P₂.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
          ENNReal.ofReal Mc)
        (hsm₁ : ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal ε₀)
        (hsm₂ : ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀),
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ Real.exp (-(8 * T)) → MagDataErrLe P₁ P₂ δ →
      ∀ {ρ SA M K : ℝ} {mA : ℝ≥0∞}, 0 ≤ SA → 0 ≤ M → 0 ≤ K → mA ≠ ⊤ →
      HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M K Rq mA →
      ∃ η β : ℝ, HabStep2Bound (fun j => 𝓕 (potDiff P₁ P₂ j)) ρ η β ∧
        η ≤ C₁ * (1 + SA + M + K) ^ 2 * T ^ (-c₀) ∧ β ≤ 2 * mA.toReal + C₂ * T ^ (-c₁) := by
  apply habStep2Bound_rate_a2 <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D.eLpNorm_a2Sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_a2Sq_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D.habStep2Bound_rate_a2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habStep2Bound_rate_a2

