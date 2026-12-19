/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.SquareSums

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Capture.SquareSums`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Capture.Files.ofRat_real'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.ofRat_real

/--
info:
'D4Packing.Capture.Files.symEntry_comm'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.symEntry_comm

/--
info:
'D4Packing.Capture.Files.symMat_symm'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.symMat_symm

/--
info:
'D4Packing.Capture.Files.foldl_add_range'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.foldl_add_range

/--
info:
'D4Packing.Capture.Files.sosQ_real'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sosQ_real

/--
info:
'D4Packing.Capture.Files.sosQ_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sosQ_nonneg

/--
info:
'D4Packing.Capture.Files.foldl_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.foldl_nonneg

/--
info:
'D4Packing.Capture.Files.den_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.den_pos

/--
info:
'D4Packing.Capture.Files.sosVal_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sosVal_nonneg

/--
info:
'D4Packing.Capture.Files.sosFam_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sosFam_nonneg
