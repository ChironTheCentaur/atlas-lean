/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.LanePack

set_option autoImplicit false

-- Three 8-bit lanes, packed and read back.
example : Nat.lanePack 8 3 (fun i => i + 1) = 1 + 2 * 256 + 3 * 65536 := by decide +kernel
example : Nat.lane 8 (1 + 2 * 256 + 3 * 65536) 1 = 2 := by decide +kernel
example : Nat.rep 5 8 3 = 5 + 5 * 256 + 5 * 65536 := by decide +kernel

-- Negative control: lane 1 is not lane 2.
example : Nat.lane 8 (1 + 2 * 256 + 3 * 65536) 1 ≠ 3 := by decide +kernel

/--
info: 'Nat.lanePack_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_zero

/--
info: 'Nat.lanePack_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_succ

/--
info: 'Nat.lanePack_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_congr

/--
info: 'Nat.lanePack_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_lt

/--
info: 'Nat.lanePack_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_add

/--
info: 'Nat.lanePack_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_mul

/--
info: 'Nat.lanePack_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_sub

/--
info: 'Nat.testBit_lanePack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.testBit_lanePack

/--
info: 'Nat.testBit_lane' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.testBit_lane

/--
info: 'Nat.testBit_lane_ge' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.testBit_lane_ge

/--
info: 'Nat.lane_lanePack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lane_lanePack

/--
info: 'Nat.testBit_lanePack'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.testBit_lanePack'

/--
info: 'Nat.lanePack_land' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_land

/--
info: 'Nat.lanePack_shiftLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_shiftLeft

/--
info: 'Nat.lanePack_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_of_zero

/--
info: 'Nat.lanePack_shiftRight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_shiftRight

/--
info: 'Nat.lanePack_shiftRight_land' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_shiftRight_land

/--
info: 'Nat.lanePack_add_len' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_add_len

/--
info: 'Nat.lanePack_regroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_regroup

/--
info: 'Nat.rep_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.rep_eq

/--
info: 'Nat.lanePack_land_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_land_mask

/--
info: 'Nat.le_of_lanes_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.le_of_lanes_check

/--
info: 'Nat.lane_lane' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lane_lane
