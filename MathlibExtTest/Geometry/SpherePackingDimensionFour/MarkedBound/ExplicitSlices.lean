/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.ExplicitSlices

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.ExplicitSlices`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.MarkedExplicit.MarkedData.toData2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.MarkedExplicit.MarkedData.toData2

/--
info:
'D4Packing.MarkedExplicit.jbS_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.MarkedExplicit.jbS_bound

/--
info:
'D4Packing.MarkedExplicit.jcS_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.MarkedExplicit.jcS_bound

/--
info:
'D4Packing.MarkedExplicit.IsTermF2.toIsTerm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.MarkedExplicit.IsTermF2.toIsTerm

/--
info:
'D4Packing.MarkedExplicit.MarkedData2.toCheck'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.MarkedExplicit.MarkedData2.toCheck

/--
info:
'D4Packing.MarkedExplicit.markedData2_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.MarkedExplicit.markedData2_sound

/--
info:
'D4Packing.MarkedExplicit.IsTermF2.nonneg_at'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.MarkedExplicit.IsTermF2.nonneg_at

/--
info:
'D4Packing.MarkedExplicit.IsCertificateF2.nonneg_at'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.MarkedExplicit.IsCertificateF2.nonneg_at
