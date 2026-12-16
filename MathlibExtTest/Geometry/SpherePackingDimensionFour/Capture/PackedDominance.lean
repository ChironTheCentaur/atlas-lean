/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.PackedDominance

open SpherePackingDimensionFour.Capture.KPack

-- The signed row sum of one packed column.
example : sumTo (fun j => (j : ℤ)) 4 = 6 := by decide

/--
info: 'SpherePackingDimensionFour.Capture.KPack.sumTo_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.sumTo_eq

/--
info: 'SpherePackingDimensionFour.Capture.KPack.xrow_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.xrow_eq

/--
info: 'SpherePackingDimensionFour.Capture.KPack.DDData.col_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.DDData.col_bound

/--
info: 'SpherePackingDimensionFour.Capture.KPack.DDData.col_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.DDData.col_eq

/--
info: 'SpherePackingDimensionFour.Capture.KPack.DDData.bz_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.DDData.bz_eq

/--
info: 'SpherePackingDimensionFour.Capture.KPack.DDData.entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.DDData.entry

/--
info: 'SpherePackingDimensionFour.Capture.KPack.DDData.dom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.DDData.dom
