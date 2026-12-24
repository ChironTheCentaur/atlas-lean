/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepStrip
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepStrip`

Axiom audit of every declaration (standard axioms only), and the statement of eq. `(two)` for smooth
outer tests in the form of the field `eqTwo` of `AngularInduction.PinnedOpen`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepStrip

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.diagUnitSetup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.diagUnitSetup

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.rate_eq_κ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.rate_eq_κ

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.frameTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.frameTests

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_rotTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_rotTest

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.offW_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.offW_congr

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_step_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_step_small

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.coeffDecay_realL4_of_vectorInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.coeffDecay_realL4_of_vectorInput

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.step_conditions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.step_conditions

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.frameTests_rot_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.frameTests_rot_right

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.frameTests_rot_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.frameTests_rot_left

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_hasStripInput_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_hasStripInput_right

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_hasStripInput_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_hasStripInput_left

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.evenStrips_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.evenStrips_holds

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.eqTwo_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.eqTwo_smooth

open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer in
open StatMech.Ising.Scaling.AngularInduction StatMech.Ising.Scaling.Law.SepBlock in
open scoped ContDiff in
/-- The body of `PinnedOpen.eqTwo` for a configuration with smooth outer tests. -/
example [MomentScales 3] {i j : Fin 3} (hij : i ≠ j) (m : ℕ)
    (h : RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m))
    (c : TwoConfig 3 m i j) (h1 : ∀ l, ContDiff ℝ ∞ (c.gm.g l)) (h2 : ∀ l, ContDiff ℝ ∞ (c.gp.g l)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = evenQ hij isingSepDensity m c x) ∧
      ∃ Y : ℕ → ℝ, Filter.Tendsto Y Filter.atTop Filter.atTop ∧ ContourGrowth F (4 * qiuμ) Y :=
  Law.TwoSep.eqTwo_smooth hij h c h1 h2

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepStrip
