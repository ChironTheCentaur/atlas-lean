/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqOneQuarter
public import Mathlib

/-!
# Tests for `Scaling.LawEqOneQuarter`

Axiom audit of 4 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawEqOneQuarter

/--
info: 'StatMech.Ising.Scaling.Law.mapsTo_two_mul_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.mapsTo_two_mul_rect

/--
info: 'StatMech.Ising.Scaling.Law.strip_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.strip_two_mul

/--
info: 'StatMech.Ising.Scaling.Law.periodic_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.periodic_frames

/--
info: 'StatMech.Ising.Scaling.Law.eq_one_qiuAt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.eq_one_qiuAt_quarter

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawEqOneQuarter
