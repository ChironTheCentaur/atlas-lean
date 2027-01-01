/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAStationary

open SpherePackingDimensionFour.Capture

-- The class A form on the substituted polynomial is the quadratic form of `RM`.
example (P : RowPQ) (D : RowDataQ) : RG P D (yPoly Bst) = qfL (RM Bst P D) := RG_yPoly Bst P D

/--
info: 'SpherePackingDimensionFour.Capture.linL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.linL_apply

/--
info: 'SpherePackingDimensionFour.Capture.qfL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.qfL_apply

/--
info: 'SpherePackingDimensionFour.Capture.qfL_vecMulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.qfL_vecMulVec

/--
info: 'SpherePackingDimensionFour.Capture.qfL_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.qfL_transpose

/--
info: 'SpherePackingDimensionFour.Capture.linL_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.linL_single

/--
info: 'SpherePackingDimensionFour.Capture.linL_e0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.linL_e0

/--
info: 'SpherePackingDimensionFour.Capture.linL_smul_e0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.linL_smul_e0

/--
info: 'SpherePackingDimensionFour.Capture.yPoly_c' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.yPoly_c

/--
info: 'SpherePackingDimensionFour.Capture.yPoly_al' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.yPoly_al

/--
info: 'SpherePackingDimensionFour.Capture.yPoly_X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.yPoly_X

/--
info: 'SpherePackingDimensionFour.Capture.linL_algebraMap_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.linL_algebraMap_mul

/--
info: 'SpherePackingDimensionFour.Capture.XvG_yPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.XvG_yPoly

/--
info: 'SpherePackingDimensionFour.Capture.utauG_yPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.utauG_yPoly

/--
info: 'SpherePackingDimensionFour.Capture.TG_yPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.TG_yPoly

/--
info: 'SpherePackingDimensionFour.Capture.pairSumG_yPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.pairSumG_yPoly

/--
info: 'SpherePackingDimensionFour.Capture.zvalG_yPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.zvalG_yPoly

/--
info: 'SpherePackingDimensionFour.Capture.fvalG_yPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.fvalG_yPoly

/--
info: 'SpherePackingDimensionFour.Capture.qfL_ite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.qfL_ite

/--
info: 'SpherePackingDimensionFour.Capture.linkG_yPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.linkG_yPoly

/--
info: 'SpherePackingDimensionFour.Capture.GG_yPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.GG_yPoly

/--
info: 'SpherePackingDimensionFour.Capture.QdG_yPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.QdG_yPoly

/--
info: 'SpherePackingDimensionFour.Capture.RG_yPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.RG_yPoly

/--
info: 'SpherePackingDimensionFour.Capture.qfL_symM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.qfL_symM

/--
info: 'SpherePackingDimensionFour.Capture.qfL_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.qfL_eq_sum
