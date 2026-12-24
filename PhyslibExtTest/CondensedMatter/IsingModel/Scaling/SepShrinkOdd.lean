/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepShrinkOdd
public import Mathlib

/-!
# Tests for `Scaling.SepShrinkOdd`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepShrinkOdd

open StatMech.Ising.Scaling.SepExtension

/--
info: 'StatMech.Ising.Scaling.SepExtension.eq_zero_of_pos_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_zero_of_pos_tests

/--
info: 'StatMech.Ising.Scaling.SepExtension.oddQ_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms oddQ_eq_integral

/--
info: 'StatMech.Ising.Scaling.SepExtension.rot_invariant_of_oddQ_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rot_invariant_of_oddQ_const

/--
info: 'StatMech.Ising.Scaling.SepExtension.isOpen_oddU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isOpen_oddU

/--
info: 'StatMech.Ising.Scaling.SepExtension.oddU_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms oddU_nonempty

/--
info: 'StatMech.Ising.Scaling.SepExtension.rot_invariant_on_oddU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rot_invariant_on_oddU

/--
info: 'StatMech.Ising.Scaling.SepExtension.extConst_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms extConst_pinned

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepShrinkOdd
