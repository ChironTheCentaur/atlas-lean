/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.RSW.CriticalBond

/-!
# Critical RSW Theorem for Bond Percolation on `ℤ²`: API and Soundness Checks

Verifies that `StatMech.RSW.CriticalBond.rsw_box_crossing_lower_halfMeasure`,
`StatMech.RSW.CriticalBond.rsw_box_crossing_two_sided_halfMeasure`, and the key intermediate
crossing bounds depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Percolation.RSW.CriticalBond

open StatMech.RSW.CriticalBond

/--
info: 'StatMech.RSW.CriticalBond.halfMeasure_horizontalCrossing_three_two_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfMeasure_horizontalCrossing_three_two_ge

/--
info: 'StatMech.RSW.CriticalBond.rsw_box_crossing_lower_halfMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rsw_box_crossing_lower_halfMeasure

/--
info: 'StatMech.RSW.CriticalBond.rsw_box_crossing_two_sided_halfMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rsw_box_crossing_two_sided_halfMeasure

end MathlibExtTest.Probability.Percolation.RSW.CriticalBond
