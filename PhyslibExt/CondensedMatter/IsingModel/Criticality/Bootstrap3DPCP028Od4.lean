/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP028Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[541/400,34/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp028_od4_s0_0 :
    pcp028_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_1 :
    pcp028_odBoxOk 4
      ⟨81, 82, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_2 :
    pcp028_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_3 :
    pcp028_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_4 :
    pcp028_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_5 :
    pcp028_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_6 :
    pcp028_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_7 :
    pcp028_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_8 :
    pcp028_odBoxOk 4
      ⟨88, 89, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_9 :
    pcp028_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_10 :
    pcp028_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_11 :
    pcp028_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_12 :
    pcp028_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_13 :
    pcp028_odBoxOk 4
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_14 :
    pcp028_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_15 :
    pcp028_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_16 :
    pcp028_odBoxOk 4
      ⟨185, 186, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_17 :
    pcp028_odBoxOk 4
      ⟨372, 373, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_18 :
    pcp028_odBoxOk 4
      ⟨373, 374, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_19 :
    pcp028_odBoxOk 4
      ⟨748, 749, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_20 :
    pcp028_odBoxOk 4
      ⟨1498, 1499, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s0_21 :
    pcp028_odBoxOk 4
      ⟨1499, 1500, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp028_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 11, 4, true⟩, ⟨81, 82, 16, 43, 11, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 13, 1, false⟩,
   ⟨178, 179, 32, 43, 10, 1, false⟩, ⟨179, 180, 32, 43, 10, 1, false⟩,
   ⟨180, 181, 32, 43, 10, 1, false⟩, ⟨181, 182, 32, 43, 10, 1, false⟩,
   ⟨182, 183, 32, 43, 11, 1, false⟩, ⟨183, 184, 32, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 11, 1, false⟩, ⟨185, 186, 32, 43, 13, 1, false⟩,
   ⟨372, 373, 64, 43, 11, 1, false⟩, ⟨373, 374, 64, 43, 13, 1, false⟩,
   ⟨748, 749, 128, 43, 13, 1, false⟩, ⟨1498, 1499, 256, 49, 13, 1, false⟩,
   ⟨1499, 1500, 256, 49, 15, 1, false⟩]
theorem pcp028_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 4 48 1 1500 256 80 16 pcp028_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp028_od4_s0 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 4
        80 16 1500 256) :=
  pcp028_oddSeg 4 80 16 (by decide) 1500 256 (by decide)
    pcp028_od4_s0_boxes rfl pcp028_od4_s0_ok

theorem pcp028_od4_s1_0 :
    pcp028_odBoxOk 4
      ⟨814, 815, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_1 :
    pcp028_odBoxOk 4
      ⟨815, 817, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_2 :
    pcp028_odBoxOk 4
      ⟨817, 819, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_3 :
    pcp028_odBoxOk 4
      ⟨819, 823, 128, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_4 :
    pcp028_odBoxOk 4
      ⟨823, 827, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_5 :
    pcp028_odBoxOk 4
      ⟨827, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_6 :
    pcp028_odBoxOk 4
      ⟨831, 835, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_7 :
    pcp028_odBoxOk 4
      ⟨835, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_8 :
    pcp028_odBoxOk 4
      ⟨839, 843, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_9 :
    pcp028_odBoxOk 4
      ⟨843, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_10 :
    pcp028_odBoxOk 4
      ⟨847, 851, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_11 :
    pcp028_odBoxOk 4
      ⟨851, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_12 :
    pcp028_odBoxOk 4
      ⟨859, 867, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_13 :
    pcp028_odBoxOk 4
      ⟨867, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_14 :
    pcp028_odBoxOk 4
      ⟨875, 883, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_15 :
    pcp028_odBoxOk 4
      ⟨883, 891, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_16 :
    pcp028_odBoxOk 4
      ⟨891, 899, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_17 :
    pcp028_odBoxOk 4
      ⟨899, 907, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_18 :
    pcp028_odBoxOk 4
      ⟨907, 915, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_19 :
    pcp028_odBoxOk 4
      ⟨915, 923, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_20 :
    pcp028_odBoxOk 4
      ⟨923, 931, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_21 :
    pcp028_odBoxOk 4
      ⟨931, 939, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_22 :
    pcp028_odBoxOk 4
      ⟨939, 947, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_23 :
    pcp028_odBoxOk 4
      ⟨947, 955, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_24 :
    pcp028_odBoxOk 4
      ⟨955, 963, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_25 :
    pcp028_odBoxOk 4
      ⟨963, 971, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_26 :
    pcp028_odBoxOk 4
      ⟨971, 979, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_27 :
    pcp028_odBoxOk 4
      ⟨979, 987, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_28 :
    pcp028_odBoxOk 4
      ⟨987, 995, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_29 :
    pcp028_odBoxOk 4
      ⟨995, 1003, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_30 :
    pcp028_odBoxOk 4
      ⟨1003, 1011, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_31 :
    pcp028_odBoxOk 4
      ⟨1011, 1019, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_32 :
    pcp028_odBoxOk 4
      ⟨1019, 1027, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_33 :
    pcp028_odBoxOk 4
      ⟨1027, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_34 :
    pcp028_odBoxOk 4
      ⟨1043, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_35 :
    pcp028_odBoxOk 4
      ⟨1059, 1075, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_36 :
    pcp028_odBoxOk 4
      ⟨1075, 1091, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_37 :
    pcp028_odBoxOk 4
      ⟨1091, 1107, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_38 :
    pcp028_odBoxOk 4
      ⟨1107, 1123, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_39 :
    pcp028_odBoxOk 4
      ⟨1123, 1139, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_40 :
    pcp028_odBoxOk 4
      ⟨1139, 1155, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_41 :
    pcp028_odBoxOk 4
      ⟨1155, 1171, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_42 :
    pcp028_odBoxOk 4
      ⟨1171, 1187, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_43 :
    pcp028_odBoxOk 4
      ⟨1187, 1203, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_44 :
    pcp028_odBoxOk 4
      ⟨1203, 1219, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_45 :
    pcp028_odBoxOk 4
      ⟨1219, 1235, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_46 :
    pcp028_odBoxOk 4
      ⟨1235, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_47 :
    pcp028_odBoxOk 4
      ⟨1251, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_48 :
    pcp028_odBoxOk 4
      ⟨1267, 1283, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_49 :
    pcp028_odBoxOk 4
      ⟨1283, 1299, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_50 :
    pcp028_odBoxOk 4
      ⟨1299, 1315, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_51 :
    pcp028_odBoxOk 4
      ⟨1315, 1331, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_52 :
    pcp028_odBoxOk 4
      ⟨1331, 1347, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_53 :
    pcp028_odBoxOk 4
      ⟨1347, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_54 :
    pcp028_odBoxOk 4
      ⟨1363, 1379, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_55 :
    pcp028_odBoxOk 4
      ⟨1379, 1395, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_56 :
    pcp028_odBoxOk 4
      ⟨1395, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_57 :
    pcp028_odBoxOk 4
      ⟨1411, 1427, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_58 :
    pcp028_odBoxOk 4
      ⟨1427, 1443, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_59 :
    pcp028_odBoxOk 4
      ⟨1443, 1459, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_60 :
    pcp028_odBoxOk 4
      ⟨1459, 1475, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_61 :
    pcp028_odBoxOk 4
      ⟨1475, 1491, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_62 :
    pcp028_odBoxOk 4
      ⟨1491, 1507, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_63 :
    pcp028_odBoxOk 4
      ⟨1507, 1523, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_64 :
    pcp028_odBoxOk 4
      ⟨1523, 1539, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_65 :
    pcp028_odBoxOk 4
      ⟨1539, 1555, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_66 :
    pcp028_odBoxOk 4
      ⟨1555, 1571, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_67 :
    pcp028_odBoxOk 4
      ⟨1571, 1587, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_68 :
    pcp028_odBoxOk 4
      ⟨1587, 1603, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_69 :
    pcp028_odBoxOk 4
      ⟨1603, 1619, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_70 :
    pcp028_odBoxOk 4
      ⟨1619, 1651, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_71 :
    pcp028_odBoxOk 4
      ⟨1651, 1683, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_72 :
    pcp028_odBoxOk 4
      ⟨1683, 1715, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_73 :
    pcp028_odBoxOk 4
      ⟨1715, 1747, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_74 :
    pcp028_odBoxOk 4
      ⟨1747, 1779, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_75 :
    pcp028_odBoxOk 4
      ⟨1779, 1811, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_76 :
    pcp028_odBoxOk 4
      ⟨1811, 1843, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_77 :
    pcp028_odBoxOk 4
      ⟨1843, 1875, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_78 :
    pcp028_odBoxOk 4
      ⟨1875, 1907, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_79 :
    pcp028_odBoxOk 4
      ⟨1907, 1939, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_80 :
    pcp028_odBoxOk 4
      ⟨1939, 1971, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_81 :
    pcp028_odBoxOk 4
      ⟨1971, 2003, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_82 :
    pcp028_odBoxOk 4
      ⟨2003, 2035, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_83 :
    pcp028_odBoxOk 4
      ⟨2035, 2067, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_84 :
    pcp028_odBoxOk 4
      ⟨2067, 2099, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_85 :
    pcp028_odBoxOk 4
      ⟨2099, 2131, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_86 :
    pcp028_odBoxOk 4
      ⟨2131, 2163, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_87 :
    pcp028_odBoxOk 4
      ⟨2163, 2227, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_88 :
    pcp028_odBoxOk 4
      ⟨2227, 2291, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_89 :
    pcp028_odBoxOk 4
      ⟨2291, 2355, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_90 :
    pcp028_odBoxOk 4
      ⟨2355, 2419, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_91 :
    pcp028_odBoxOk 4
      ⟨2419, 2483, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_92 :
    pcp028_odBoxOk 4
      ⟨2483, 2547, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_93 :
    pcp028_odBoxOk 4
      ⟨2547, 2611, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_94 :
    pcp028_odBoxOk 4
      ⟨2611, 2675, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_95 :
    pcp028_odBoxOk 4
      ⟨2675, 2739, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_96 :
    pcp028_odBoxOk 4
      ⟨2739, 2803, 128, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_97 :
    pcp028_odBoxOk 4
      ⟨2803, 2867, 128, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_98 :
    pcp028_odBoxOk 4
      ⟨2867, 2931, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_99 :
    pcp028_odBoxOk 4
      ⟨2931, 2995, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_100 :
    pcp028_odBoxOk 4
      ⟨2995, 3059, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_101 :
    pcp028_odBoxOk 4
      ⟨3059, 3123, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_102 :
    pcp028_odBoxOk 4
      ⟨3123, 3251, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_103 :
    pcp028_odBoxOk 4
      ⟨3251, 3379, 128, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_104 :
    pcp028_odBoxOk 4
      ⟨3379, 3507, 128, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_105 :
    pcp028_odBoxOk 4
      ⟨3507, 3635, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_106 :
    pcp028_odBoxOk 4
      ⟨3635, 3763, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_107 :
    pcp028_odBoxOk 4
      ⟨3763, 3891, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_108 :
    pcp028_odBoxOk 4
      ⟨3891, 4019, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_109 :
    pcp028_odBoxOk 4
      ⟨4019, 4147, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_110 :
    pcp028_odBoxOk 4
      ⟨4147, 4275, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_111 :
    pcp028_odBoxOk 4
      ⟨4275, 4403, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_112 :
    pcp028_odBoxOk 4
      ⟨4403, 4531, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_113 :
    pcp028_odBoxOk 4
      ⟨4531, 4659, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_114 :
    pcp028_odBoxOk 4
      ⟨4659, 4787, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_115 :
    pcp028_odBoxOk 4
      ⟨4787, 4915, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_116 :
    pcp028_odBoxOk 4
      ⟨4915, 5043, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_117 :
    pcp028_odBoxOk 4
      ⟨5043, 5299, 128, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_118 :
    pcp028_odBoxOk 4
      ⟨5299, 5555, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_119 :
    pcp028_odBoxOk 4
      ⟨5555, 5811, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_120 :
    pcp028_odBoxOk 4
      ⟨11622, 11955, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od4_s1_121 :
    pcp028_odBoxOk 4
      ⟨11955, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp028_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨814, 815, 128, 42, 13, 1, false⟩, ⟨815, 817, 128, 42, 13, 1, false⟩,
   ⟨817, 819, 128, 42, 11, 1, false⟩, ⟨819, 823, 128, 42, 15, 2, false⟩,
   ⟨823, 827, 128, 42, 11, 1, false⟩, ⟨827, 831, 128, 42, 11, 1, false⟩,
   ⟨831, 835, 128, 42, 10, 1, false⟩, ⟨835, 839, 128, 42, 10, 1, false⟩,
   ⟨839, 843, 128, 42, 9, 1, false⟩, ⟨843, 847, 128, 42, 9, 1, false⟩,
   ⟨847, 851, 128, 42, 9, 1, false⟩, ⟨851, 859, 128, 42, 12, 1, false⟩,
   ⟨859, 867, 128, 42, 10, 1, false⟩, ⟨867, 875, 128, 42, 9, 1, false⟩,
   ⟨875, 883, 128, 42, 9, 1, false⟩, ⟨883, 891, 128, 42, 9, 1, false⟩,
   ⟨891, 899, 128, 42, 9, 1, false⟩, ⟨899, 907, 128, 41, 9, 1, false⟩,
   ⟨907, 915, 128, 41, 9, 1, false⟩, ⟨915, 923, 128, 41, 8, 1, false⟩,
   ⟨923, 931, 128, 41, 8, 1, false⟩, ⟨931, 939, 128, 41, 8, 1, false⟩,
   ⟨939, 947, 128, 41, 7, 1, false⟩, ⟨947, 955, 128, 41, 7, 1, false⟩,
   ⟨955, 963, 128, 41, 7, 1, false⟩, ⟨963, 971, 128, 41, 7, 1, false⟩,
   ⟨971, 979, 128, 41, 7, 1, false⟩, ⟨979, 987, 128, 41, 7, 1, false⟩,
   ⟨987, 995, 128, 41, 7, 1, false⟩, ⟨995, 1003, 128, 41, 7, 1, false⟩,
   ⟨1003, 1011, 128, 41, 7, 1, false⟩, ⟨1011, 1019, 128, 41, 7, 1, false⟩,
   ⟨1019, 1027, 128, 41, 7, 1, false⟩, ⟨1027, 1043, 128, 40, 11, 1, false⟩,
   ⟨1043, 1059, 128, 40, 9, 1, false⟩, ⟨1059, 1075, 128, 40, 9, 1, false⟩,
   ⟨1075, 1091, 128, 40, 9, 1, false⟩, ⟨1091, 1107, 128, 40, 9, 1, false⟩,
   ⟨1107, 1123, 128, 40, 8, 1, false⟩, ⟨1123, 1139, 128, 40, 8, 1, false⟩,
   ⟨1139, 1155, 128, 40, 8, 1, false⟩, ⟨1155, 1171, 128, 39, 7, 1, false⟩,
   ⟨1171, 1187, 128, 39, 7, 1, false⟩, ⟨1187, 1203, 128, 39, 7, 1, false⟩,
   ⟨1203, 1219, 128, 39, 7, 1, false⟩, ⟨1219, 1235, 128, 39, 7, 1, false⟩,
   ⟨1235, 1251, 128, 39, 7, 1, false⟩, ⟨1251, 1267, 128, 39, 7, 1, false⟩,
   ⟨1267, 1283, 128, 39, 7, 1, false⟩, ⟨1283, 1299, 128, 38, 7, 1, false⟩,
   ⟨1299, 1315, 128, 38, 7, 1, false⟩, ⟨1315, 1331, 128, 38, 7, 1, false⟩,
   ⟨1331, 1347, 128, 38, 7, 1, false⟩, ⟨1347, 1363, 128, 38, 7, 1, false⟩,
   ⟨1363, 1379, 128, 38, 7, 1, false⟩, ⟨1379, 1395, 128, 38, 7, 1, false⟩,
   ⟨1395, 1411, 128, 38, 7, 1, false⟩, ⟨1411, 1427, 128, 37, 7, 1, false⟩,
   ⟨1427, 1443, 128, 37, 7, 1, false⟩, ⟨1443, 1459, 128, 37, 6, 1, false⟩]
def pcp028_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨1459, 1475, 128, 37, 6, 1, false⟩, ⟨1475, 1491, 128, 37, 6, 1, false⟩,
   ⟨1491, 1507, 128, 37, 6, 1, false⟩, ⟨1507, 1523, 128, 37, 5, 1, false⟩,
   ⟨1523, 1539, 128, 37, 5, 1, false⟩, ⟨1539, 1555, 128, 36, 5, 1, false⟩,
   ⟨1555, 1571, 128, 36, 5, 1, false⟩, ⟨1571, 1587, 128, 36, 5, 1, false⟩,
   ⟨1587, 1603, 128, 36, 5, 1, false⟩, ⟨1603, 1619, 128, 36, 5, 1, false⟩,
   ⟨1619, 1651, 128, 36, 8, 1, false⟩, ⟨1651, 1683, 128, 36, 7, 1, false⟩,
   ⟨1683, 1715, 128, 35, 7, 1, false⟩, ⟨1715, 1747, 128, 35, 6, 1, false⟩,
   ⟨1747, 1779, 128, 35, 6, 1, false⟩, ⟨1779, 1811, 128, 35, 5, 1, false⟩,
   ⟨1811, 1843, 128, 34, 5, 1, false⟩, ⟨1843, 1875, 128, 34, 5, 1, false⟩,
   ⟨1875, 1907, 128, 34, 5, 1, false⟩, ⟨1907, 1939, 128, 34, 5, 1, false⟩,
   ⟨1939, 1971, 128, 33, 5, 1, false⟩, ⟨1971, 2003, 128, 33, 5, 1, false⟩,
   ⟨2003, 2035, 128, 33, 5, 1, false⟩, ⟨2035, 2067, 128, 33, 5, 1, false⟩,
   ⟨2067, 2099, 128, 32, 5, 1, false⟩, ⟨2099, 2131, 128, 32, 5, 1, false⟩,
   ⟨2131, 2163, 128, 32, 5, 1, false⟩, ⟨2163, 2227, 128, 32, 7, 1, false⟩,
   ⟨2227, 2291, 128, 31, 6, 1, false⟩, ⟨2291, 2355, 128, 31, 5, 1, false⟩,
   ⟨2355, 2419, 128, 30, 5, 1, false⟩, ⟨2419, 2483, 128, 30, 5, 1, false⟩,
   ⟨2483, 2547, 128, 29, 5, 1, false⟩, ⟨2547, 2611, 128, 29, 5, 1, false⟩,
   ⟨2611, 2675, 128, 28, 5, 1, false⟩, ⟨2675, 2739, 128, 28, 5, 1, false⟩,
   ⟨2739, 2803, 128, 27, 5, 1, false⟩, ⟨2803, 2867, 128, 27, 4, 1, false⟩,
   ⟨2867, 2931, 128, 26, 5, 0, false⟩, ⟨2931, 2995, 128, 26, 5, 0, false⟩,
   ⟨2995, 3059, 128, 25, 5, 0, false⟩, ⟨3059, 3123, 128, 25, 5, 0, false⟩,
   ⟨3123, 3251, 128, 24, 7, 1, false⟩, ⟨3251, 3379, 128, 23, 5, 1, false⟩,
   ⟨3379, 3507, 128, 22, 5, 1, false⟩, ⟨3507, 3635, 128, 21, 6, 0, false⟩,
   ⟨3635, 3763, 128, 20, 5, 0, false⟩, ⟨3763, 3891, 128, 19, 5, 0, false⟩,
   ⟨3891, 4019, 128, 18, 5, 0, false⟩, ⟨4019, 4147, 128, 17, 5, 0, false⟩,
   ⟨4147, 4275, 128, 16, 5, 0, false⟩, ⟨4275, 4403, 128, 15, 4, 0, false⟩,
   ⟨4403, 4531, 128, 14, 4, 0, false⟩, ⟨4531, 4659, 128, 13, 4, 0, false⟩,
   ⟨4659, 4787, 128, 12, 4, 0, false⟩, ⟨4787, 4915, 128, 11, 4, 0, false⟩,
   ⟨4915, 5043, 128, 10, 4, 0, false⟩, ⟨5043, 5299, 128, 9, 6, 1, false⟩,
   ⟨5299, 5555, 128, 7, 5, 0, false⟩, ⟨5555, 5811, 128, 5, 5, 0, false⟩]
def pcp028_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨11622, 11955, 256, 3, 3, 0, false⟩, ⟨11955, 12288, 256, 2, 2, 0, false⟩]
def pcp028_od4_s1_boxes : List OddFastBox :=
  pcp028_od4_s1_boxes_c0 ++ pcp028_od4_s1_boxes_c1 ++ pcp028_od4_s1_boxes_c2
private theorem pcp028_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 4 48 1 12288 256
      1459 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 4 48 1 12288 256
      814 128 (pcp028_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_59 <|
  hr
private theorem pcp028_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 4 48 1 12288 256
      5811 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 4 48 1 12288 256
      1459 128 (pcp028_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_119 <|
  hr
private theorem pcp028_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 4 48 1 12288 256
      5811 128 pcp028_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od4_s1_121 <|
  checkOddSegFast_nil (by decide)
theorem pcp028_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 4 48 1 12288 256
      814 128 pcp028_od4_s1_boxes = true :=
  pcp028_od4_s1_ok_s0 <|
  pcp028_od4_s1_ok_s1 <|
  pcp028_od4_s1_ok_last

theorem pcp028_od4_s1 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 4
        814 128 12288 256) :=
  pcp028_oddSeg 4 814 128 (by decide) 12288 256 (by decide)
    pcp028_od4_s1_boxes rfl pcp028_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
