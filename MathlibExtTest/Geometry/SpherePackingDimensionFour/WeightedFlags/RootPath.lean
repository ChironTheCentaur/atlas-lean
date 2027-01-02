/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootPath

set_option autoImplicit false

open D4Packing.Scalar.Dep D4Packing.Scalar.Dep.Root

example : idx (5 + 43 * 7 + 3741 * 2) = ![5, 2, 7] := idx_enc (by norm_num) (by norm_num) (by norm_num)

-- The masks on the real layout, read by the kernel: `zB` marks `b = 0`, `zX` marks `x = 0`,
-- `zR` marks `i = 0`.
example : Nat.lane 66 zB (5 + 3741 * 3) = 2 ^ 66 - 1 := by decide +kernel
example : Nat.lane 66 zX (5 + 43 * 9) = 2 ^ 66 - 1 := by decide +kernel
example : Nat.lane 66 zR (43 * 100) = 2 ^ 66 - 1 := by decide +kernel

-- Negative controls: `b = 1`, `x = 1`, `i = 1` are not marked, and a lane holding `2^60` trips
-- the mask of the high bits.
example : Nat.lane 66 zB (43 + 3741 * 3) = 0 := by decide +kernel
example : Nat.lane 66 zX (3741 + 5) = 0 := by decide +kernel
example : Nat.lane 66 zR (43 * 100 + 1) = 0 := by decide +kernel
example : 2 ^ 60 * 2 ^ (66 * 1000) &&& hiC ≠ 0 := by decide +kernel

/--
info: 'D4Packing.Scalar.Dep.Root.eq_lanePack_lane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.eq_lanePack_lane

/--
info: 'D4Packing.Scalar.Dep.Root.lanesLt_of_land' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.lanesLt_of_land

/--
info: 'D4Packing.Scalar.Dep.Root.idx_enc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.idx_enc

/--
info: 'D4Packing.Scalar.Dep.Root.enc_idx' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.enc_idx

/--
info: 'D4Packing.Scalar.Dep.Root.idx_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.idx_le

/--
info: 'D4Packing.Scalar.Dep.Root.idx_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.idx_B

/--
info: 'D4Packing.Scalar.Dep.Root.idx_B'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.idx_B'

/--
info: 'D4Packing.Scalar.Dep.Root.idx_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.idx_X

/--
info: 'D4Packing.Scalar.Dep.Root.idx_X'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.idx_X'

/--
info: 'D4Packing.Scalar.Dep.Root.idx_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.idx_R

/--
info: 'D4Packing.Scalar.Dep.Root.lowH_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.lowH_eq

/--
info: 'D4Packing.Scalar.Dep.Root.lowC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.lowC_eq

/--
info: 'D4Packing.Scalar.Dep.Root.zX_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.zX_eq

/--
info: 'D4Packing.Scalar.Dep.Root.zR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.zR_eq

/--
info: 'D4Packing.Scalar.Dep.Root.zB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.zB_eq

/--
info: 'D4Packing.Scalar.Dep.Root.walkP_append' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.walkP_append

/--
info: 'D4Packing.Scalar.Dep.Root.ofChunks_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.ofChunks_eq

/--
info: 'D4Packing.Scalar.Dep.Root.block_of_ofChunks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.block_of_ofChunks

/--
info: 'D4Packing.Scalar.Dep.Root.rootN_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.rootN_eq

/--
info: 'D4Packing.Scalar.Dep.Root.lower_halfB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.lower_halfB

/--
info: 'D4Packing.Scalar.Dep.Root.lower_halfX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.lower_halfX

/--
info: 'D4Packing.Scalar.Dep.Root.lower_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.lower_cut

/--
info: 'D4Packing.Scalar.Dep.Root.lower_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.lower_walk

/--
info: 'D4Packing.Scalar.Dep.Root.root_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.root_lower

/--
info: 'D4Packing.Scalar.Dep.Root.rootN_hiC' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.rootN_hiC

/--
info: 'D4Packing.Scalar.Dep.Root.leafP_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leafP_lower

/--
info: 'D4Packing.Scalar.Dep.Root.leafP_lanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leafP_lanes

/--
info: 'D4Packing.Scalar.Dep.Root.leafP_chunk_sound_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leafP_chunk_sound_aux

/--
info: 'D4Packing.Scalar.Dep.Root.bnorm_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.bnorm_congr

/--
info: 'D4Packing.Scalar.Dep.Root.leafP_chunk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leafP_chunk_sound
