/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.BernsteinTensor

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.BernsteinTensor`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Scalar.Dep.convert_eq'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.convert_eq

/--
info:
'D4Packing.Scalar.Dep.convertOK_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.convertOK_iff

/--
info:
'D4Packing.Scalar.Dep.length_convert'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.length_convert

/--
info:
'D4Packing.Scalar.Dep.tv_convert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.tv_convert

/--
info:
'D4Packing.Scalar.Dep.rv_rowL'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.rv_rowL

/--
info:
'D4Packing.Scalar.Dep.evZ_flatMap_ite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.evZ_flatMap_ite

/--
info:
'D4Packing.Scalar.Dep.evZ_colL'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.evZ_colL

/--
info:
'D4Packing.Scalar.Dep.shift_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.shift_sum

/--
info:
'D4Packing.Scalar.Dep.sum_baseL'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.sum_baseL

/--
info:
'D4Packing.Scalar.Dep.cols_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.cols_sum

/--
info:
'D4Packing.Scalar.Dep.Edep_clear'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.Edep_clear

/--
info:
'D4Packing.Scalar.Dep.convert_eval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.convert_eval
