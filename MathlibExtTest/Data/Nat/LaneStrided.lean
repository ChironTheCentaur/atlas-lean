/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.LaneStrided

set_option autoImplicit false

-- One fiber of three 8-bit lanes `[1, 2, 3]` (`s = 1`, `n = 2`): the Horner steps give the
-- unnormalized Bernstein coefficients `[1, 2·1 + 2, 1 + 2 + 3]` of `1 + 2 r + 3 r²`.
example : Nat.hornerP 8 1 255 (1 + 2 * 256 + 3 * 65536) 2 = 1 + 4 * 256 + 6 * 65536 := by
  decide +kernel

-- Lanewise multiplication by `[1, 2, 1]`.
example : Nat.unAxP 8 1 255 [1, 2, 1] (1 + 2 * 256 + 3 * 65536) 3 = 1 + 4 * 256 + 3 * 65536 := by
  decide +kernel

-- Three 4-bit lanes spread to 8-bit lanes.
example : Nat.spread 4 8 20 3 (1 + 2 * 16 + 3 * 256) = 1 + 2 * 256 + 3 * 65536 := by
  decide +kernel

example : Nat.axIdx 43 86 (5 + 43 * 7) = 7 := by decide +kernel

-- Negative control: the Horner steps change the lanes.
example : Nat.hornerP 8 1 255 (1 + 2 * 256 + 3 * 65536) 2 ≠ 1 + 2 * 256 + 3 * 65536 := by
  decide +kernel

/--
info: 'Nat.axIdx_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.axIdx_le

/--
info: 'Nat.mul_axIdx_le' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Nat.mul_axIdx_le

/--
info: 'Nat.mod_add_of_lt'' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.mod_add_of_lt'

/--
info: 'Nat.mod_sub_of_le'' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.mod_sub_of_le'

/--
info: 'Nat.mod_pred_of_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.mod_pred_of_zero

/--
info: 'Nat.div_add_mul'' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Nat.div_add_mul'

/--
info: 'Nat.div_sub_mul'' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Nat.div_sub_mul'

/--
info: 'Nat.le_of_le_axIdx' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Nat.le_of_le_axIdx

/--
info: 'Nat.axIdx_add_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.axIdx_add_mul

/--
info: 'Nat.axIdx_sub_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.axIdx_sub_mul

/--
info: 'Nat.add_mul_lt_of_axIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.add_mul_lt_of_axIdx

/--
info: 'Nat.axIdx_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.axIdx_tail

/--
info: 'Nat.axIdx_sub_of_zero'' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.axIdx_sub_of_zero'

/--
info: 'Nat.axIdx_shift_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.axIdx_shift_iff

/--
info: 'Nat.axIdx_shift_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.axIdx_shift_tail

/--
info: 'Nat.lanePack_shift_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lanePack_shift_mask

/--
info: 'Nat.lvlF_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lvlF_lt

/--
info: 'Nat.LanesLt.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.LanesLt.mono

/--
info: 'Nat.lvlP_lanePack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lvlP_lanePack

/--
info: 'Nat.iterate_lvlF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.iterate_lvlF

/--
info: 'Nat.land_mask_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.land_mask_eq

/--
info: 'Nat.halfLP_lanePack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.halfLP_lanePack

/--
info: 'Nat.halfRP_lanePack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.halfRP_lanePack

/--
info: 'Nat.HF_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.HF_succ

/--
info: 'Nat.hornerP_lanePack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.hornerP_lanePack

/--
info: 'Nat.unAxP_lanePack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.unAxP_lanePack

/--
info: 'Nat.lane_mod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.lane_mod

/--
info: 'Nat.lane_shiftRight' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Nat.lane_shiftRight

/--
info: 'Nat.spreadSlow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.spreadSlow_eq

/--
info: 'Nat.spread_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.spread_eq
