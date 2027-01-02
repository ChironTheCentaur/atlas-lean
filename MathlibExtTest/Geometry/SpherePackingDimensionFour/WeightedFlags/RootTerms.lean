/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootTerms

set_option autoImplicit false

-- The literal has the 223 terms of `termsB 42`.
example : D4Packing.Scalar.Dep.termsLit.length = 223 := by decide +kernel

/--
info: 'D4Packing.Scalar.Dep.termsB_eq_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsB_eq_pieces

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_0

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_1

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_2

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_3

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_4

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_5

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_6

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_7

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_8

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_9

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_10

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_11

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_12

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_13

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_14

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_15

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_16

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_17

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_18' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_18

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_19' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_19

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_20

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_21' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_21

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_22' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_22

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_23' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_23

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_24' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_24

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_25' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_25

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_26' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_26

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_27' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_27

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_28' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_28

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_29' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_29

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_30' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_30

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_31' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_31

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_32

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_33' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_33

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_34' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_34

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_35' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_35

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_36' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_36

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_37' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_37

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_38' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_38

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_39' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_39

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_40

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_41' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_41

/--
info: 'D4Packing.Scalar.Dep.termsBJpiece_42' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJpiece_42

/--
info: 'D4Packing.Scalar.Dep.termsBJtail_42' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBJtail_42

/--
info: 'D4Packing.Scalar.Dep.termsBtail_42' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsBtail_42

/--
info: 'D4Packing.Scalar.Dep.termsB_42' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.termsB_42
