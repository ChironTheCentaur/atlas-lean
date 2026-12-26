/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D

open MeasureTheory
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D

/-! Statement freeze and axiom audit for MS6c-2a step 3. -/

/-- The amplitude size is frame-free and controls `Ẋ^{1/2}_ζ` with one power of `τ`. -/
example (τ : ℝ) (F : HabFrame) (a : 𝓢(R3, ℂ)) :
    ‖habEmbedDot τ F a‖ ≤ Real.sqrt ((1 + 4 * |τ|) * (ampM a).toReal) ∧ ampM a < ⊤ :=
  ⟨norm_habEmbedDot_le_ampM τ F a, ampM_lt_top F a⟩

/-- The three pieces, as stated. -/
example {P₁ P₂ : MagPot} {R₀ τ : ℝ} {F : HabFrame} {Φ₁ : HabXDotSp τ F → R3 → ℂ} {DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ}
    {Φ₂ : HabXDotSp τ F.neg → R3 → ℂ} {DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ}
    (hR₁ : HabRealise6 τ F Φ₁ DΦ₁) (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂)
    (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    ‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) (Φ₂ ψ₂) (fun j => DΦ₂ (unitE j) ψ₂) x‖ ≤
        ‖B‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ ∧
    ‖∫ x, stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) a₂ (sGrad a₂) x‖ ≤
        ‖B‖ * ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) ∧
    ‖∫ x, stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) (Φ₂ ψ₂)
        (fun j => DΦ₂ (unitE j) ψ₂) x‖ ≤ ‖B‖ * ‖ψ₁‖ * ‖ψ₂‖ :=
  stepZero_pieces_le hR₁ hR₂ hP₁ hP₂ hB a₁ a₂ ψ₁ ψ₂

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D.stepZero_pieces_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepZero_pieces_le
