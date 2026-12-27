/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticExample3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleBump3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleErr3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExample3D

/-! Statement freeze and axiom audit for UnboundedMagneticExample3D. -/

/-- `curlHm1Sq_ne_zero`, as stated. -/
example {H : Fin 3 → R3 → ℝ} (h0 : ∀ x, H 0 x = 0) (h1 : ∀ x, H 1 x = 0)
    (hi : Integrable (fun x => (H 2 x : ℂ))) (hne : ∫ x, (H 2 x : ℂ) ≠ 0) : curlHm1Sq H ≠ 0 := by
  apply curlHm1Sq_ne_zero <;> assumption

/-- `qHm1Sq_ne_zero`, as stated. -/
example {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg : ∀ j x, g j x = 0)
    (hi : Integrable g0) (hne : ∫ x, g0 x ≠ 0) : qHm1Sq g0 g ≠ 0 := by
  apply qHm1Sq_ne_zero <;> assumption

/-- `habMag_thmA_example`, as stated. -/
example {ε₀ s t M δ : ℝ} (hε : 0 < ε₀) (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ ∧ HabMagClass ε₀ s t M P₂ ∧
      MagDataErrLe P₁ P₂ δ ∧ curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) ≠ 0 ∧
      qHm1Sq (fun x => P₁.g0 x - P₂.g0 x) (fun j x => P₁.g j x - P₂.g j x) ≠ 0 := by
  apply habMag_thmA_example <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExample3D.curlHm1Sq_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curlHm1Sq_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExample3D.qHm1Sq_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qHm1Sq_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExample3D.habMag_thmA_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habMag_thmA_example

