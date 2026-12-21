/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP099Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,1027/2000]x[51/40,257/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp099_od4_s0_0 :
    pcp099_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_1 :
    pcp099_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_2 :
    pcp099_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_3 :
    pcp099_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_4 :
    pcp099_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_5 :
    pcp099_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_6 :
    pcp099_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_7 :
    pcp099_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_8 :
    pcp099_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_9 :
    pcp099_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_10 :
    pcp099_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_11 :
    pcp099_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_12 :
    pcp099_odBoxOk 4
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_13 :
    pcp099_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_14 :
    pcp099_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_15 :
    pcp099_odBoxOk 4
      ⟨185, 186, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_16 :
    pcp099_odBoxOk 4
      ⟨372, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_17 :
    pcp099_odBoxOk 4
      ⟨373, 374, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_18 :
    pcp099_odBoxOk 4
      ⟨374, 375, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_19 :
    pcp099_odBoxOk 4
      ⟨1500, 1501, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s0_20 :
    pcp099_odBoxOk 4
      ⟨1501, 1502, 256, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp099_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 12, 1, false⟩, ⟨180, 181, 32, 43, 10, 1, false⟩,
   ⟨181, 182, 32, 43, 10, 1, false⟩, ⟨182, 183, 32, 43, 11, 1, false⟩,
   ⟨183, 184, 32, 43, 11, 1, false⟩, ⟨184, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 186, 32, 43, 12, 1, false⟩, ⟨372, 373, 64, 43, 12, 1, false⟩,
   ⟨373, 374, 64, 43, 13, 1, false⟩, ⟨374, 375, 64, 43, 14, 1, false⟩,
   ⟨1500, 1501, 256, 49, 14, 1, false⟩, ⟨1501, 1502, 256, 49, 17, 2, false⟩]
theorem pcp099_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 4 48 1 1502 256 80 16 pcp099_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp099_od4_s0 :
    OnRect 1024 1027 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp099_alpha 48 1 4
        80 16 1502 256) :=
  pcp099_oddSeg 4 80 16 (by decide) 1502 256 (by decide)
    pcp099_od4_s0_boxes rfl pcp099_od4_s0_ok

theorem pcp099_od4_s1_0 :
    pcp099_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_1 :
    pcp099_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_2 :
    pcp099_odBoxOk 4
      ⟨391, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_3 :
    pcp099_odBoxOk 4
      ⟨393, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_4 :
    pcp099_odBoxOk 4
      ⟨395, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_5 :
    pcp099_odBoxOk 4
      ⟨397, 401, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_6 :
    pcp099_odBoxOk 4
      ⟨401, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_7 :
    pcp099_odBoxOk 4
      ⟨405, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_8 :
    pcp099_odBoxOk 4
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_9 :
    pcp099_odBoxOk 4
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_10 :
    pcp099_odBoxOk 4
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_11 :
    pcp099_odBoxOk 4
      ⟨421, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_12 :
    pcp099_odBoxOk 4
      ⟨429, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_13 :
    pcp099_odBoxOk 4
      ⟨437, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_14 :
    pcp099_odBoxOk 4
      ⟨445, 453, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_15 :
    pcp099_odBoxOk 4
      ⟨453, 461, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_16 :
    pcp099_odBoxOk 4
      ⟨461, 469, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_17 :
    pcp099_odBoxOk 4
      ⟨469, 477, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_18 :
    pcp099_odBoxOk 4
      ⟨477, 485, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_19 :
    pcp099_odBoxOk 4
      ⟨485, 493, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_20 :
    pcp099_odBoxOk 4
      ⟨493, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_21 :
    pcp099_odBoxOk 4
      ⟨509, 525, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_22 :
    pcp099_odBoxOk 4
      ⟨525, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_23 :
    pcp099_odBoxOk 4
      ⟨541, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_24 :
    pcp099_odBoxOk 4
      ⟨557, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_25 :
    pcp099_odBoxOk 4
      ⟨573, 589, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_26 :
    pcp099_odBoxOk 4
      ⟨589, 605, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_27 :
    pcp099_odBoxOk 4
      ⟨605, 621, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_28 :
    pcp099_odBoxOk 4
      ⟨621, 637, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_29 :
    pcp099_odBoxOk 4
      ⟨637, 653, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_30 :
    pcp099_odBoxOk 4
      ⟨653, 669, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_31 :
    pcp099_odBoxOk 4
      ⟨669, 685, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_32 :
    pcp099_odBoxOk 4
      ⟨685, 701, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_33 :
    pcp099_odBoxOk 4
      ⟨701, 717, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_34 :
    pcp099_odBoxOk 4
      ⟨717, 749, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_35 :
    pcp099_odBoxOk 4
      ⟨749, 781, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_36 :
    pcp099_odBoxOk 4
      ⟨781, 813, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_37 :
    pcp099_odBoxOk 4
      ⟨813, 845, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_38 :
    pcp099_odBoxOk 4
      ⟨845, 877, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_39 :
    pcp099_odBoxOk 4
      ⟨877, 909, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_40 :
    pcp099_odBoxOk 4
      ⟨909, 941, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_41 :
    pcp099_odBoxOk 4
      ⟨941, 973, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_42 :
    pcp099_odBoxOk 4
      ⟨973, 1005, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_43 :
    pcp099_odBoxOk 4
      ⟨1005, 1037, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_44 :
    pcp099_odBoxOk 4
      ⟨1037, 1069, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_45 :
    pcp099_odBoxOk 4
      ⟨1069, 1101, 64, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_46 :
    pcp099_odBoxOk 4
      ⟨1101, 1165, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_47 :
    pcp099_odBoxOk 4
      ⟨1165, 1229, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_48 :
    pcp099_odBoxOk 4
      ⟨1229, 1293, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_49 :
    pcp099_odBoxOk 4
      ⟨1293, 1357, 64, 28, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_50 :
    pcp099_odBoxOk 4
      ⟨1357, 1421, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_51 :
    pcp099_odBoxOk 4
      ⟨1421, 1485, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_52 :
    pcp099_odBoxOk 4
      ⟨1485, 1549, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_53 :
    pcp099_odBoxOk 4
      ⟨1549, 1613, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_54 :
    pcp099_odBoxOk 4
      ⟨1613, 1677, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_55 :
    pcp099_odBoxOk 4
      ⟨1677, 1741, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_56 :
    pcp099_odBoxOk 4
      ⟨1741, 1805, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_57 :
    pcp099_odBoxOk 4
      ⟨1805, 1933, 64, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_58 :
    pcp099_odBoxOk 4
      ⟨1933, 2061, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_59 :
    pcp099_odBoxOk 4
      ⟨2061, 2189, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_60 :
    pcp099_odBoxOk 4
      ⟨2189, 2317, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_61 :
    pcp099_odBoxOk 4
      ⟨2317, 2445, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_62 :
    pcp099_odBoxOk 4
      ⟨2445, 2573, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_63 :
    pcp099_odBoxOk 4
      ⟨2573, 2701, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_64 :
    pcp099_odBoxOk 4
      ⟨2701, 2829, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_65 :
    pcp099_odBoxOk 4
      ⟨5658, 5901, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp099_od4_s1_66 :
    pcp099_odBoxOk 4
      ⟨5901, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp099_od4_s1_boxes : List OddFastBox :=
  [⟨779, 780, 128, 42, 13, 1, false⟩, ⟨390, 391, 64, 42, 13, 1, false⟩,
   ⟨391, 393, 64, 42, 13, 1, false⟩, ⟨393, 395, 64, 42, 11, 1, false⟩,
   ⟨395, 397, 64, 42, 11, 1, false⟩, ⟨397, 401, 64, 42, 12, 1, false⟩,
   ⟨401, 405, 64, 42, 11, 1, false⟩, ⟨405, 409, 64, 42, 10, 1, false⟩,
   ⟨409, 413, 64, 42, 9, 1, false⟩, ⟨413, 417, 64, 42, 9, 1, false⟩,
   ⟨417, 421, 64, 42, 9, 1, false⟩, ⟨421, 429, 64, 42, 10, 1, false⟩,
   ⟨429, 437, 64, 42, 9, 1, false⟩, ⟨437, 445, 64, 42, 9, 1, false⟩,
   ⟨445, 453, 64, 42, 8, 1, false⟩, ⟨453, 461, 64, 41, 8, 1, false⟩,
   ⟨461, 469, 64, 41, 7, 1, false⟩, ⟨469, 477, 64, 41, 7, 1, false⟩,
   ⟨477, 485, 64, 41, 7, 1, false⟩, ⟨485, 493, 64, 41, 7, 1, false⟩,
   ⟨493, 509, 64, 41, 9, 1, false⟩, ⟨509, 525, 64, 41, 8, 1, false⟩,
   ⟨525, 541, 64, 40, 7, 1, false⟩, ⟨541, 557, 64, 40, 7, 1, false⟩,
   ⟨557, 573, 64, 40, 7, 1, false⟩, ⟨573, 589, 64, 40, 7, 1, false⟩,
   ⟨589, 605, 64, 39, 6, 1, false⟩, ⟨605, 621, 64, 39, 6, 1, false⟩,
   ⟨621, 637, 64, 39, 6, 1, false⟩, ⟨637, 653, 64, 39, 6, 1, false⟩,
   ⟨653, 669, 64, 38, 5, 1, false⟩, ⟨669, 685, 64, 38, 5, 1, false⟩,
   ⟨685, 701, 64, 38, 5, 1, false⟩, ⟨701, 717, 64, 38, 5, 1, false⟩,
   ⟨717, 749, 64, 37, 8, 1, false⟩, ⟨749, 781, 64, 37, 7, 1, false⟩,
   ⟨781, 813, 64, 36, 6, 1, false⟩, ⟨813, 845, 64, 36, 6, 1, false⟩,
   ⟨845, 877, 64, 35, 5, 1, false⟩, ⟨877, 909, 64, 35, 5, 1, false⟩,
   ⟨909, 941, 64, 34, 5, 1, false⟩, ⟨941, 973, 64, 34, 5, 1, false⟩,
   ⟨973, 1005, 64, 33, 5, 1, false⟩, ⟨1005, 1037, 64, 33, 5, 1, false⟩,
   ⟨1037, 1069, 64, 32, 5, 1, false⟩, ⟨1069, 1101, 64, 32, 4, 1, false⟩,
   ⟨1101, 1165, 64, 31, 7, 1, false⟩, ⟨1165, 1229, 64, 30, 6, 1, false⟩,
   ⟨1229, 1293, 64, 29, 5, 1, false⟩, ⟨1293, 1357, 64, 28, 8, 0, false⟩,
   ⟨1357, 1421, 64, 27, 6, 0, false⟩, ⟨1421, 1485, 64, 26, 5, 0, false⟩,
   ⟨1485, 1549, 64, 25, 5, 0, false⟩, ⟨1549, 1613, 64, 24, 5, 0, false⟩,
   ⟨1613, 1677, 64, 23, 4, 0, false⟩, ⟨1677, 1741, 64, 22, 4, 0, false⟩,
   ⟨1741, 1805, 64, 21, 4, 0, false⟩, ⟨1805, 1933, 64, 20, 6, 1, false⟩,
   ⟨1933, 2061, 64, 18, 6, 0, false⟩, ⟨2061, 2189, 64, 16, 5, 0, false⟩,
   ⟨2189, 2317, 64, 14, 5, 0, false⟩, ⟨2317, 2445, 64, 12, 5, 0, false⟩,
   ⟨2445, 2573, 64, 10, 5, 0, false⟩, ⟨2573, 2701, 64, 8, 4, 0, false⟩,
   ⟨2701, 2829, 64, 6, 4, 0, false⟩, ⟨5658, 5901, 128, 4, 3, 0, false⟩,
   ⟨5901, 6144, 128, 2, 2, 0, false⟩]
theorem pcp099_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp099_pPos pcp099_pNeg pcp099_pPosCol pcp099_pNegCol
      1024 1027 2550 2570 2000 4 48 1 6144 128 779 128 pcp099_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp099_od4_s1_66 <|
  checkOddSegFast_nil (by decide)

theorem pcp099_od4_s1 :
    OnRect 1024 1027 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp099_alpha 48 1 4
        779 128 6144 128) :=
  pcp099_oddSeg 4 779 128 (by decide) 6144 128 (by decide)
    pcp099_od4_s1_boxes rfl pcp099_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
