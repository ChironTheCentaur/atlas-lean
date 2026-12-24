/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenFrame
public import Mathlib

/-!
# Tests for `Scaling.TruncatedEvenFrame`

Axiom audit of every theorem of the file (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenFrame

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenFrame.HasEvenChart.add_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.TruncatedEvenFrame.HasEvenChart.add_period

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenFrame.eq_two_of_hasEvenChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.TruncatedEvenFrame.eq_two_of_hasEvenChart

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_truncations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_truncations

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_cost_truncations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_cost_truncations

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_truncations_qiu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_truncations_qiu

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_polar

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_lawPolar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_lawPolar

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_lawPolar_sepTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.TruncatedEvenFrame.hasEvenChart_of_lawPolar_sepTwo

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenFrame
