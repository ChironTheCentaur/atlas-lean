/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootLeaf0

set_option autoImplicit false

set_option Elab.async false

open D4Packing.Scalar.Dep D4Packing.Scalar.Dep.Root

-- Negative control, on the real data: with the bias raised by `2^40` (every entry lowered), block 7
-- fails the test.
example : leafPass 66 100 42 (2 ^ 50 + 2 ^ 40) theta0 leafC7 = false := by decide +kernel

/--
info: 'D4Packing.Scalar.Dep.Root.leafCs_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leafCs_length

/--
info: 'D4Packing.Scalar.Dep.Root.leafCs_lt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leafCs_lt

/--
info: 'D4Packing.Scalar.Dep.Root.leafLit0_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leafLit0_block

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_0

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_1

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_2

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_3

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_4

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_5

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_6

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_7

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_8

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_9

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_10

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_11

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_12

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_13

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_14

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_15

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_16

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_17

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_18' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_18

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_19' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_19

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_20

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_21' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_21

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_22' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_22

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_23' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_23

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_24' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_24

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_25' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_25

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_26' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_26

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_27' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_27

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_28' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_28

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_29' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_29

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_30' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_30

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_31' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_31

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_32

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_33' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_33

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_34' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_34

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_35' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_35

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_36' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_36

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_37' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_37

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_38' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_38

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_block_39' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_block_39

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_blocks

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_sound
