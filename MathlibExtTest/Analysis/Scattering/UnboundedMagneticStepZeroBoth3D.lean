/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D

/-! Statement freeze and axiom audit for MS6c-2a step 2b. -/

/-- The identity with both slots realised (`Φ` on `Ẋ_ζ`, `Φ₂` on `Ẋ_{−ζ}`), as stated. -/
example {P₁ P₂ : MagPot} {R₀ τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ}
    {DΦ : R3 → HabXDotSp τ F → R3 → ℂ} {Φ₂ : HabXDotSp τ F.neg → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ} (hR₁ : HabRealise6 τ F Φ DΦ)
    (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    B ψ₁ ψ₂ = ∫ x, stepZeroIntegrand P₁ P₂ (Φ ψ₁) (fun j => DΦ (unitE j) ψ₁) (Φ₂ ψ₂)
      (fun j => DΦ₂ (unitE j) ψ₂) x :=
  stepZero_identity_both hR₁ hR₂ hP₁ hP₂ hB ψ₁ ψ₂

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D.stepZero_identity_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepZero_identity_both
