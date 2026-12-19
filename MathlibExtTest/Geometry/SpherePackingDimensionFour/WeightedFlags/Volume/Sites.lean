/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Volume.Sites

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Volume.Sites`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.VolumeBound.sign_lemma'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.VolumeBound.sign_lemma

/--
info:
'D4Packing.VolumeBound.affineIndependent_of_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.VolumeBound.affineIndependent_of_neg

/--
info:
'D4Packing.VolumeBound.circ_of_isCircum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.VolumeBound.circ_of_isCircum

/--
info:
'D4Packing.VolumeBound.core'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.VolumeBound.core

/--
info:
'D4Packing.VolumeBound.lem_sites'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.VolumeBound.lem_sites
