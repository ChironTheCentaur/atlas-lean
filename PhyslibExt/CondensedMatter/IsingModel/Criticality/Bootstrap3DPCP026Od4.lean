/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP026Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[51/40,257/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp026_od4_s0_0 :
    pcp026_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_1 :
    pcp026_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_2 :
    pcp026_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_3 :
    pcp026_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_4 :
    pcp026_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_5 :
    pcp026_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_6 :
    pcp026_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_7 :
    pcp026_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_8 :
    pcp026_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_9 :
    pcp026_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_10 :
    pcp026_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_11 :
    pcp026_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_12 :
    pcp026_odBoxOk 4
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_13 :
    pcp026_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_14 :
    pcp026_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_15 :
    pcp026_odBoxOk 4
      ⟨185, 186, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_16 :
    pcp026_odBoxOk 4
      ⟨372, 373, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_17 :
    pcp026_odBoxOk 4
      ⟨373, 374, 64, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s0_18 :
    pcp026_odBoxOk 4
      ⟨1496, 1497, 256, 49, 15, 2, false⟩ = true := by
  decide +kernel
def pcp026_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 12, 1, false⟩, ⟨180, 181, 32, 43, 10, 1, false⟩,
   ⟨181, 182, 32, 43, 10, 1, false⟩, ⟨182, 183, 32, 43, 11, 1, false⟩,
   ⟨183, 184, 32, 43, 11, 1, false⟩, ⟨184, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 186, 32, 43, 13, 1, false⟩, ⟨372, 373, 64, 43, 13, 1, false⟩,
   ⟨373, 374, 64, 43, 17, 1, false⟩, ⟨1496, 1497, 256, 49, 15, 2, false⟩]
theorem pcp026_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 4 48 1 1497 256 80 16 pcp026_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od4_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 4
        80 16 1497 256) :=
  pcp026_oddSeg 4 80 16 (by decide) 1497 256 (by decide)
    pcp026_od4_s0_boxes rfl pcp026_od4_s0_ok

theorem pcp026_od4_s1_0 :
    pcp026_odBoxOk 4
      ⟨1565, 1567, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_1 :
    pcp026_odBoxOk 4
      ⟨1567, 1571, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_2 :
    pcp026_odBoxOk 4
      ⟨1571, 1579, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_3 :
    pcp026_odBoxOk 4
      ⟨1579, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_4 :
    pcp026_odBoxOk 4
      ⟨1587, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_5 :
    pcp026_odBoxOk 4
      ⟨1595, 1611, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_6 :
    pcp026_odBoxOk 4
      ⟨1611, 1627, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_7 :
    pcp026_odBoxOk 4
      ⟨1627, 1643, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_8 :
    pcp026_odBoxOk 4
      ⟨1643, 1659, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_9 :
    pcp026_odBoxOk 4
      ⟨1659, 1675, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_10 :
    pcp026_odBoxOk 4
      ⟨1675, 1707, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_11 :
    pcp026_odBoxOk 4
      ⟨1707, 1739, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_12 :
    pcp026_odBoxOk 4
      ⟨1739, 1771, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_13 :
    pcp026_odBoxOk 4
      ⟨1771, 1803, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_14 :
    pcp026_odBoxOk 4
      ⟨1803, 1835, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_15 :
    pcp026_odBoxOk 4
      ⟨1835, 1867, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_16 :
    pcp026_odBoxOk 4
      ⟨1867, 1899, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_17 :
    pcp026_odBoxOk 4
      ⟨1899, 1931, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_18 :
    pcp026_odBoxOk 4
      ⟨1931, 1963, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_19 :
    pcp026_odBoxOk 4
      ⟨1963, 2027, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_20 :
    pcp026_odBoxOk 4
      ⟨2027, 2091, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_21 :
    pcp026_odBoxOk 4
      ⟨2091, 2155, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_22 :
    pcp026_odBoxOk 4
      ⟨2155, 2219, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_23 :
    pcp026_odBoxOk 4
      ⟨2219, 2283, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_24 :
    pcp026_odBoxOk 4
      ⟨2283, 2347, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_25 :
    pcp026_odBoxOk 4
      ⟨2347, 2411, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_26 :
    pcp026_odBoxOk 4
      ⟨2411, 2475, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_27 :
    pcp026_odBoxOk 4
      ⟨2475, 2539, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_28 :
    pcp026_odBoxOk 4
      ⟨2539, 2603, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_29 :
    pcp026_odBoxOk 4
      ⟨2603, 2667, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_30 :
    pcp026_odBoxOk 4
      ⟨2667, 2731, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_31 :
    pcp026_odBoxOk 4
      ⟨2731, 2795, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_32 :
    pcp026_odBoxOk 4
      ⟨2795, 2859, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_33 :
    pcp026_odBoxOk 4
      ⟨2859, 2987, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_34 :
    pcp026_odBoxOk 4
      ⟨2987, 3115, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_35 :
    pcp026_odBoxOk 4
      ⟨3115, 3243, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_36 :
    pcp026_odBoxOk 4
      ⟨3243, 3371, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_37 :
    pcp026_odBoxOk 4
      ⟨3371, 3499, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_38 :
    pcp026_odBoxOk 4
      ⟨3499, 3627, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_39 :
    pcp026_odBoxOk 4
      ⟨3627, 3755, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_40 :
    pcp026_odBoxOk 4
      ⟨3755, 3883, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_41 :
    pcp026_odBoxOk 4
      ⟨3883, 4011, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_42 :
    pcp026_odBoxOk 4
      ⟨4011, 4139, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_43 :
    pcp026_odBoxOk 4
      ⟨4139, 4267, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_44 :
    pcp026_odBoxOk 4
      ⟨4267, 4395, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_45 :
    pcp026_odBoxOk 4
      ⟨4395, 4651, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_46 :
    pcp026_odBoxOk 4
      ⟨4651, 4907, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_47 :
    pcp026_odBoxOk 4
      ⟨4907, 5163, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_48 :
    pcp026_odBoxOk 4
      ⟨5163, 5419, 256, 28, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_49 :
    pcp026_odBoxOk 4
      ⟨5419, 5675, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_50 :
    pcp026_odBoxOk 4
      ⟨5675, 5931, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_51 :
    pcp026_odBoxOk 4
      ⟨5931, 6187, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_52 :
    pcp026_odBoxOk 4
      ⟨6187, 6443, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_53 :
    pcp026_odBoxOk 4
      ⟨6443, 6699, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_54 :
    pcp026_odBoxOk 4
      ⟨6699, 6955, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_55 :
    pcp026_odBoxOk 4
      ⟨6955, 7211, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_56 :
    pcp026_odBoxOk 4
      ⟨7211, 7723, 256, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_57 :
    pcp026_odBoxOk 4
      ⟨7723, 8235, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_58 :
    pcp026_odBoxOk 4
      ⟨8235, 8747, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_59 :
    pcp026_odBoxOk 4
      ⟨8747, 9259, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_60 :
    pcp026_odBoxOk 4
      ⟨9259, 9771, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_61 :
    pcp026_odBoxOk 4
      ⟨9771, 10283, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_62 :
    pcp026_odBoxOk 4
      ⟨10283, 10795, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_63 :
    pcp026_odBoxOk 4
      ⟨10795, 11307, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_64 :
    pcp026_odBoxOk 4
      ⟨22614, 23595, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od4_s1_65 :
    pcp026_odBoxOk 4
      ⟨23595, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp026_od4_s1_boxes : List OddFastBox :=
  [⟨1565, 1567, 256, 42, 12, 1, false⟩, ⟨1567, 1571, 256, 42, 12, 1, false⟩,
   ⟨1571, 1579, 256, 42, 12, 1, false⟩, ⟨1579, 1587, 256, 42, 11, 1, false⟩,
   ⟨1587, 1595, 256, 42, 11, 1, false⟩, ⟨1595, 1611, 256, 42, 11, 1, false⟩,
   ⟨1611, 1627, 256, 42, 10, 1, false⟩, ⟨1627, 1643, 256, 42, 9, 1, false⟩,
   ⟨1643, 1659, 256, 42, 9, 1, false⟩, ⟨1659, 1675, 256, 42, 9, 1, false⟩,
   ⟨1675, 1707, 256, 42, 11, 1, false⟩, ⟨1707, 1739, 256, 42, 9, 1, false⟩,
   ⟨1739, 1771, 256, 42, 9, 1, false⟩, ⟨1771, 1803, 256, 42, 8, 1, false⟩,
   ⟨1803, 1835, 256, 41, 8, 1, false⟩, ⟨1835, 1867, 256, 41, 7, 1, false⟩,
   ⟨1867, 1899, 256, 41, 7, 1, false⟩, ⟨1899, 1931, 256, 41, 7, 1, false⟩,
   ⟨1931, 1963, 256, 41, 7, 1, false⟩, ⟨1963, 2027, 256, 41, 10, 1, false⟩,
   ⟨2027, 2091, 256, 41, 8, 1, false⟩, ⟨2091, 2155, 256, 40, 7, 1, false⟩,
   ⟨2155, 2219, 256, 40, 7, 1, false⟩, ⟨2219, 2283, 256, 40, 7, 1, false⟩,
   ⟨2283, 2347, 256, 40, 7, 1, false⟩, ⟨2347, 2411, 256, 39, 6, 1, false⟩,
   ⟨2411, 2475, 256, 39, 6, 1, false⟩, ⟨2475, 2539, 256, 39, 6, 1, false⟩,
   ⟨2539, 2603, 256, 39, 6, 1, false⟩, ⟨2603, 2667, 256, 38, 5, 1, false⟩,
   ⟨2667, 2731, 256, 38, 5, 1, false⟩, ⟨2731, 2795, 256, 38, 5, 1, false⟩,
   ⟨2795, 2859, 256, 38, 5, 1, false⟩, ⟨2859, 2987, 256, 37, 8, 1, false⟩,
   ⟨2987, 3115, 256, 37, 7, 1, false⟩, ⟨3115, 3243, 256, 36, 6, 1, false⟩,
   ⟨3243, 3371, 256, 36, 6, 1, false⟩, ⟨3371, 3499, 256, 35, 5, 1, false⟩,
   ⟨3499, 3627, 256, 35, 5, 1, false⟩, ⟨3627, 3755, 256, 34, 5, 1, false⟩,
   ⟨3755, 3883, 256, 34, 5, 1, false⟩, ⟨3883, 4011, 256, 33, 5, 1, false⟩,
   ⟨4011, 4139, 256, 33, 5, 1, false⟩, ⟨4139, 4267, 256, 32, 5, 1, false⟩,
   ⟨4267, 4395, 256, 32, 5, 1, false⟩, ⟨4395, 4651, 256, 31, 7, 1, false⟩,
   ⟨4651, 4907, 256, 30, 6, 1, false⟩, ⟨4907, 5163, 256, 29, 5, 1, false⟩,
   ⟨5163, 5419, 256, 28, 11, 0, false⟩, ⟨5419, 5675, 256, 27, 6, 0, false⟩,
   ⟨5675, 5931, 256, 26, 5, 0, false⟩, ⟨5931, 6187, 256, 25, 5, 0, false⟩,
   ⟨6187, 6443, 256, 24, 5, 0, false⟩, ⟨6443, 6699, 256, 23, 4, 0, false⟩,
   ⟨6699, 6955, 256, 22, 4, 0, false⟩, ⟨6955, 7211, 256, 21, 4, 0, false⟩,
   ⟨7211, 7723, 256, 20, 6, 1, false⟩, ⟨7723, 8235, 256, 18, 6, 0, false⟩,
   ⟨8235, 8747, 256, 16, 5, 0, false⟩, ⟨8747, 9259, 256, 14, 5, 0, false⟩,
   ⟨9259, 9771, 256, 12, 5, 0, false⟩, ⟨9771, 10283, 256, 10, 5, 0, false⟩,
   ⟨10283, 10795, 256, 8, 4, 0, false⟩, ⟨10795, 11307, 256, 6, 4, 0, false⟩,
   ⟨22614, 23595, 512, 4, 3, 0, false⟩, ⟨23595, 24576, 512, 2, 2, 0, false⟩]
theorem pcp026_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 4 48 1 24576 512 1565 256 pcp026_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od4_s1_65 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od4_s1 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 4
        1565 256 24576 512) :=
  pcp026_oddSeg 4 1565 256 (by decide) 24576 512 (by decide)
    pcp026_od4_s1_boxes rfl pcp026_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
