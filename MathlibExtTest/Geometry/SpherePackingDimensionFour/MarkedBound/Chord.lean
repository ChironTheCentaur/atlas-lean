/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Chord

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Chord`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Marked.Windows.sum_n'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.Windows.sum_n

/--
info:
'D4Packing.Marked.kap_mono_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.kap_mono_left

/--
info:
'D4Packing.Marked.kap_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.kap_mono

/--
info:
'D4Packing.Marked.kap_top'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.kap_top

/--
info:
'D4Packing.Marked.lem_chord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.lem_chord

/--
info:
'D4Packing.Marked.heavy_solves'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.heavy_solves
