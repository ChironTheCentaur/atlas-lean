/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepOuter
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepOuter`

Axiom audit of every declaration (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepOuter

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_cutoff1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_cutoff1

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.cut2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.cut2

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_cut2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.contDiff_cut2

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_cut2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.continuous_cut2

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.abs_le_of_cut2_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.abs_le_of_cut2_ne

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.cut2_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.cut2_eq_one

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.offsetBox_of_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.offsetBox_of_margin

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.edgeDataOff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.edgeDataOff

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.summable_norm_coeffE_offU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.summable_norm_coeffE_offU

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_monoApprox_offU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_monoApprox_offU

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_isQiuSide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_isQiuSide

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepOuter
