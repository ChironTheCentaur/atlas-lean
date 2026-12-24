/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepSwap
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepSwap`

Axiom audit of every declaration (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepSwap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.move

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.pos_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.pos_move

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.move_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.move_move

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.move_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.move_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.move_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.move_eq

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.swap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.swap_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.swap_swap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.swapLin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.swapLin

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.swapLin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.swapLin_apply

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.swapLin_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.swapLin_comp

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.swap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.swap_eq

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.abs_det_swapLin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.abs_det_swapLin

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.continuous_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.continuous_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.continuous_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.continuous_move

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.continuous_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.continuous_swap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.measurePreserving_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.measurePreserving_swap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.swapEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.swapEquiv

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.integral_eq_integral_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.integral_eq_integral_move

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepSwap
