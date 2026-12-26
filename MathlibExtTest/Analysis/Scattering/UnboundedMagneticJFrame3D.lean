/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D

/-! Statement freeze and axiom audit for UnboundedMagneticJFrame3D. -/

variable {τ : ℝ} {F : HabFrame}
/-- `integral_jDot_rem_split`, as stated. -/
example {g a₁ a₂ w₁ w₂ k : R3 → ℂ} (hg : MemLp g 3 μB)
    (ha₁ : MemLp a₁ 6 μB) (ha₂ : MemLp a₂ 6 μB) (hw₁ : MemLp w₁ 2 μB ∧ MemLp w₁ 6 μB)
    (hw₂ : MemLp w₂ 2 μB) (hamp : ∀ x ∈ Metric.ball (0 : R3) 1, a₁ x * a₂ x = k x) :
    ∫ x, g x * ((a₁ x + w₁ x) * (a₂ x + w₂ x) - k x) ∂μB =
      (∫ x, g x * a₁ x * w₂ x ∂μB) + (∫ x, g x * a₂ x * w₁ x ∂μB) +
        ∫ x, g x * w₁ x * w₂ x ∂μB := by
  apply integral_jDot_rem_split <;> assumption

/-- `norm_habJ_le_frame`, as stated. -/
example {P₁ P₂ : MagPot} {R₀ δ : ℝ} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hA₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
    (hA₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    (hδ : MagDataErrLe P₁ P₂ δ) (hτ : 1 ≤ τ) (U : Rot) (r : ℝ)
    {Φ₁ : HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {DΦ₁ : R3 → HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {Φ₂ : HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    (hR₁ : HabRealise6 τ (rotHabFrame U) Φ₁ DΦ₁) (hR₂ : HabRealise6 τ (rotHabFrame U).neg Φ₂ DΦ₂)
    {B : HabXDotSp τ (rotHabFrame U) →L[ℂ] HabXDotSp τ (rotHabFrame U).neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ (rotHabFrame U) u) (habEmbedDot τ (rotHabFrame U).neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ (rotHabFrame U)) (ψ₂ : HabXDotSp τ (rotHabFrame U).neg)
    (hu₁ : IsMagSolB P₁ (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
      (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)))
    (hu₂ : IsMagSolB P₂.negA (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
      (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)))
    {gs : R3 → ℂ} (hs : ContDiff ℝ (⊤ : ℕ∞) gs) (hsc : HasCompactSupport gs) {K : ℝ}
    (hK : ∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x)‖ ≤ K)
    (hamp : ∀ x ∈ Metric.ball (0 : R3) 1, a₁ x * a₂ x =
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) :
    ‖habJ (fun j => 𝓕 (potDiff P₁ P₂ j)) r U‖ ≤
      (δ * h1NormB (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
            (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
          h1NormB (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
            (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) +
        (‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x‖ +
          ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
            ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖))) / (2 * τ) +
      (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal *
        ((eLpNorm (⇑a₁) 6 μB).toReal * (eLpNorm (Φ₂ ψ₂) 2 μB).toReal +
          (eLpNorm (⇑a₂) 6 μB).toReal * (eLpNorm (Φ₁ ψ₁) 2 μB).toReal) +
      ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ +
      (K + 1) * ∫ x, ‖jDot U (potDiff P₁ P₂) x - gs x‖ := by
  apply norm_habJ_le_frame <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D.integral_jDot_rem_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_jDot_rem_split

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D.norm_habJ_le_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habJ_le_frame

