/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSRotStrip
public import Mathlib

/-!
# Tests for `Scaling.ContinuumOSRotStrip`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSRotStrip

open StatMech.Ising.Scaling.Transfer

/--
info: 'StatMech.Ising.Scaling.Transfer.hol_transferS_hvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hol_transferS_hvec

/--
info: 'StatMech.Ising.Scaling.Transfer.GoodT.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GoodT.lower

/--
info: 'StatMech.Ising.Scaling.Transfer.hvec_eq_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hvec_eq_hol

/--
info: 'StatMech.Ising.Scaling.Transfer.chartV_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartV_ofReal

/--
info: 'StatMech.Ising.Scaling.Transfer.chartV1_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartV1_ofReal

/--
info: 'StatMech.Ising.Scaling.Transfer.stripData_of_gram_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stripData_of_gram_wide

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_stripData_chartV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_stripData_chartV

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_stripVector_chartV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_stripVector_chartV

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_wStripVector_chartV1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_wStripVector_chartV1

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_wStripVector_chartV2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_wStripVector_chartV2

/--
info: 'StatMech.Ising.Scaling.Transfer.derivPair_chartV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms derivPair_chartV

/--
info: 'StatMech.Ising.Scaling.Transfer.derivPair_chartV1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms derivPair_chartV1

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_offsetFourierDecay_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_offsetFourierDecay_chart

/--
info: 'StatMech.Ising.Scaling.Transfer.coordRot_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coordRot_tangent

/--
info: 'StatMech.Ising.Scaling.Transfer.diagRot_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms diagRot_tangent

/--
info: 'StatMech.Ising.Scaling.Transfer.normalRate_coordFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms normalRate_coordFrame

/--
info: 'StatMech.Ising.Scaling.Transfer.normalRate_diagFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms normalRate_diagFrame

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSRotStrip
