/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAStationary

open SpherePackingDimensionFour.Capture

-- The stationary substitution satisfies the identity `TestE` asks for.
example : 1 - Bst * Est = Mst * Smat := stat_eq

/--
info: 'SpherePackingDimensionFour.Capture.freeS_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.freeS_injective

/--
info: 'SpherePackingDimensionFour.Capture.freeInv_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.freeInv_spec

/--
info: 'SpherePackingDimensionFour.Capture.Bst_mul_Est' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.Bst_mul_Est

/--
info: 'SpherePackingDimensionFour.Capture.Mst_mul_Smat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.Mst_mul_Smat

/--
info: 'SpherePackingDimensionFour.Capture.Mst_mul_Smat'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.Mst_mul_Smat'

/--
info: 'SpherePackingDimensionFour.Capture.stat_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.stat_row

/--
info: 'SpherePackingDimensionFour.Capture.stat_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.stat_eq
