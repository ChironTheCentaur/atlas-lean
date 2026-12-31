/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D

/-!
# Tests for `ChordLaunchSmooth6_3D`

Axiom audits, a negative control (the exit-radius hypothesis removed, the same closing term
fails), and an instance of `isUnit_fderiv_fwdFlow` for the zero field.
-/

open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D
open MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

set_option maxSynthPendingDepth 3

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The zero field is a valid input. -/
example (q : E3) (τ : ℝ) (hτ : 0 ≤ τ) :
    IsUnit (fderiv ℝ (fun q => fwdFlow (LipschitzWith.const (0 : E3)) q τ) q) :=
  isUnit_fderiv_fwdFlow _ (lipschitzWith_neg (LipschitzWith.const (0 : E3))) contDiff_const q hτ

/-- Negative control: without `‖x₁‖ + ρ < Rx` the closing term does not apply. -/
example {f : E3 → ℝ} {g₁ : Form3D} {c₀ c₀' R r₀ C M C' M' : ℝ}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) (hg₄ : ContDiff ℝ 4 g₁) (hf₄ : ContDiff ℝ 4 f)
    {x₁ : E3} {ρ Rx : ℝ} (hRx : ‖x₁‖ + ρ < Rx) :
    ∃ U : Set (E3 × E3), IsOpen U ∧ Metric.closedBall x₁ ρ ×ˢ Metric.sphere (0 : E3) 1 ⊆ U ∧
      ContDiffOn ℝ 2 (fun p : E3 × E3 => (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂
        (p.1, p.2) (-⟪p.1, p.2⟫ + Real.sqrt (⟪p.1, p.2⟫ ^ 2 + Rx ^ 2 - ‖p.1‖ ^ 2))) U ∧
      ∀ p ∈ U, IsUnit ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂
        (p.1, p.2) (-⟪p.1, p.2⟫ + Real.sqrt (⟪p.1, p.2⟫ ^ 2 + Rx ^ 2 - ‖p.1‖ ^ 2))) := by
  fail_if_success (clear hRx; exact chord_launchSmooth6 hR hc₀ hc₀' hg₁ hg₂ hE hg₄ hf₄ ‹_›)
  exact chord_launchSmooth6 hR hc₀ hc₀' hg₁ hg₂ hE hg₄ hf₄ hRx

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D.chord_launchSmooth6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_launchSmooth6

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D.isUnit_chord_DΦ₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_chord_DΦ₂

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D.isUnit_fderiv_fwdFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_fderiv_fwdFlow

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D.fwdFlow_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fwdFlow_reverse
