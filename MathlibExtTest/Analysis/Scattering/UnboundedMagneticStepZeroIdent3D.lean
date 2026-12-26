/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D

open MeasureTheory
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D

/-! Statement freeze and axiom audit for MS6c-2a step 2a. -/

/-- The identity with one realised slot, as stated (`Φ` realises `Ẋ_{−ζ}`). -/
example {P₁ P₂ : MagPot} {R₀ τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F.neg → R3 → ℂ}
    {DΦ : R3 → HabXDotSp τ F.neg → R3 → ℂ} (hR : HabRealise6 τ F.neg Φ DΦ)
    (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (u : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ F.neg) :
    B (habEmbedDot τ F u) ψ =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) (Φ ψ) (fun j => DΦ (unitE j) ψ) x :=
  stepZero_identity_left hR hP₁ hP₂ hB u ψ

/-- The pairing, as stated. -/
example {P₁ P₂ : MagPot} {R₀ τ : ℝ} {G : HabFrame} {Φ : HabXDotSp τ G → R3 → ℂ}
    {DΦ : R3 → HabXDotSp τ G → R3 → ℂ} (hR : HabRealise6 τ G Φ DΦ)
    (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (u : 𝓢(R3, ℂ)) :
    (Continuous fun ψ => ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) (Φ ψ)
      (fun j => DΦ (unitE j) ψ) x) ∧
    ∀ ψ, Integrable fun x => stepZeroIntegrand P₁ P₂ u (sGrad u) (Φ ψ)
      (fun j => DΦ (unitE j) ψ) x :=
  pair_stepZero_left hR hP₁ hP₂ u

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D.stepZero_identity_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepZero_identity_left
