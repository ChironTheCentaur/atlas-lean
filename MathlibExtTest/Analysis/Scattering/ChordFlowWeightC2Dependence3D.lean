/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D

/-!
# Tests for `ChordFlowWeightC2Dependence3D`

Axiom audits, a negative control (the `C⁴` factor hypothesis removed, the same closing term
fails), and an instance of `contDiff_twoD` for the zero field.
-/

open MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D CollarMetricBounds)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

set_option maxSynthPendingDepth 3

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The zero field is a valid input. -/
example : ContDiff ℝ 2 (fun z : E3 × ℝ =>
    twoD (LipschitzWith.const (0 : E3)) (lipschitzWith_neg (LipschitzWith.const (0 : E3)))
      z.1 z.2) :=
  contDiff_twoD _ _ contDiff_const

/-- Negative control: without the `C⁴` factor the closing term does not apply. -/
example {f : E3 → ℝ} {g₁ : Form3D} {c₀ c₀' R r₀ C M C' M' : ℝ}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) (hg₄ : ContDiff ℝ 4 g₁) (hf₄ : ContDiff ℝ 4 f) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    ContDiff ℝ 2 (fun p => (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ p τ) := by
  fail_if_success (clear hf₄; exact (chord_DΦ₂_contDiff_two hR hc₀ hc₀' hg₁ hg₂ hE hg₄ ‹_›).2 τ hτ)
  exact (chord_DΦ₂_contDiff_two hR hc₀ hc₀' hg₁ hg₂ hE hg₄ hf₄).2 τ hτ

/--
info: 'MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D.chord_DΦ₂_contDiff_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_DΦ₂_contDiff_two

/--
info: 'MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D.chord_DΦ₂_partial_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_DΦ₂_partial_bounds

/--
info: 'MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D.contDiff_twoD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_twoD

/--
info: 'MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D.contDiffOn_augFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_augFlow

/--
info: 'MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D.hasDerivAt_twoD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_twoD

/--
info: 'MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D.exists_bound_partial_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_partial_two
