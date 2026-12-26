/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D

/-! Statement freeze and axiom audit for UnboundedMagneticJForm3D. -/

variable {P₁ P₂ : MagPot} {R₀ : ℝ}
/-- `stepZeroIntegrand_jPot`, as stated. -/
example (U : Rot) (P₁ P₂ : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ)
    (v : R3 → ℂ) (H : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand (jPot U P₁ P₂) zeroPot u G v H x = jDot U (potDiff P₁ P₂) x * u x * v x := by
  apply stepZeroIntegrand_jPot <;> assumption

/-- `stepZeroD0_jPot`, as stated. -/
example (U : Rot) (P₁ P₂ : MagPot) :
    stepZeroD0 (jPot U P₁ P₂) zeroPot = jDot U (potDiff P₁ P₂) := by
  apply stepZeroD0_jPot <;> assumption

/-- `norm_integral_jDot_ww_le`, as stated. -/
example (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Rot) (τ : ℝ), 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabStepZeroSmall τ F (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (ε ^ 2)) →
      ∀ (Φ₁ : HabXDotSp τ F → R3 → ℂ) (DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ)
        (Φ₂ : HabXDotSp τ F.neg → R3 → ℂ) (DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ),
        HabRealise6 τ F Φ₁ DΦ₁ → HabRealise6 τ F.neg Φ₂ DΦ₂ →
        ∀ (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg),
          ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ ≤ C * ε * ‖ψ₁‖ * ‖ψ₂‖ := by
  apply norm_integral_jDot_ww_le <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D.stepZeroIntegrand_jPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepZeroIntegrand_jPot

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D.stepZeroD0_jPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepZeroD0_jPot

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D.norm_integral_jDot_ww_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_jDot_ww_le

