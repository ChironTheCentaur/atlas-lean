/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D

/-! Statement freeze and axiom audit for UnboundedMagneticJBound3D. -/

variable {P₁ P₂ : MagPot} {R₀ τ : ℝ} {F : HabFrame}
variable {Φ₁ : HabXDotSp τ F → R3 → ℂ} {DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ}
  {Φ₂ : HabXDotSp τ F.neg → R3 → ℂ} {DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ}
/-- `integral_stepZero_cgoF_split`, as stated. -/
example (hR₁ : HabRealise6 τ F Φ₁ DΦ₁)
    (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    Integrable (stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂)
      (cgoDF DΦ₂ a₂ ψ₂)) ∧
    ∫ x, stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂)
      (cgoDF DΦ₂ a₂ ψ₂) x =
      (∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x) +
      (∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) (Φ₂ ψ₂) (fun j => DΦ₂ (unitE j) ψ₂) x) +
      (∫ x, stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) a₂ (sGrad a₂) x) +
      ∫ x, stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) (Φ₂ ψ₂)
        (fun j => DΦ₂ (unitE j) ψ₂) x := by
  apply integral_stepZero_cgoF_split <;> assumption

/-- `norm_integral_stepZero_cgoF_le`, as stated. -/
example (hR₁ : HabRealise6 τ F Φ₁ DΦ₁)
    (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    (hR : R₀ < 1) {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    ‖∫ x, stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂)
      (cgoDF DΦ₂ a₂ ψ₂) x ∂μB‖ ≤
      ‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x‖ +
        ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
          ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) := by
  apply norm_integral_stepZero_cgoF_le <;> assumption

/-- `norm_integral_mul3_le`, as stated. -/
example {μ : Measure R3} {g h k : R3 → ℂ} (hg : MemLp g 3 μ)
    (hh : MemLp h 6 μ) (hk : MemLp k 2 μ) :
    ‖∫ x, g x * h x * k x ∂μ‖ ≤
      (eLpNorm g 3 μ).toReal * (eLpNorm h 6 μ).toReal * (eLpNorm k 2 μ).toReal := by
  apply norm_integral_mul3_le <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D.integral_stepZero_cgoF_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_stepZero_cgoF_split

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D.norm_integral_stepZero_cgoF_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_stepZero_cgoF_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D.norm_integral_mul3_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_mul3_le

