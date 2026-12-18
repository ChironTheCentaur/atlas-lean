/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Marked

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Marked`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Marked.single_form'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.single_form

/--
info:
'D4Packing.Marked.lem_global'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.lem_global

/--
info:
'D4Packing.Marked.System.IsTerm.nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.System.IsTerm.nonneg

/--
info:
'D4Packing.Marked.System.IsCertificate.nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.System.IsCertificate.nonneg

/--
info:
'D4Packing.Marked.mean_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.mean_le

/--
info:
'D4Packing.Marked.marked_exclusion_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.marked_exclusion_of

/--
info:
'D4Packing.Marked.neg_one_le_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.neg_one_le_inner

/--
info:
'D4Packing.Marked.domains_cover'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.domains_cover
