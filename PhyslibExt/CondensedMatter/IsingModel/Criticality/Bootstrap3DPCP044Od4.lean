/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP044Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[537/400,541/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp044_od4_s0_0 :
    pcp044_odBoxOk 4
      ⟨80, 81, 16, 43, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_1 :
    pcp044_odBoxOk 4
      ⟨81, 82, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_2 :
    pcp044_odBoxOk 4
      ⟨82, 83, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_3 :
    pcp044_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_4 :
    pcp044_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_5 :
    pcp044_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_6 :
    pcp044_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_7 :
    pcp044_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_8 :
    pcp044_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_9 :
    pcp044_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_10 :
    pcp044_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_11 :
    pcp044_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_12 :
    pcp044_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_13 :
    pcp044_odBoxOk 4
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_14 :
    pcp044_odBoxOk 4
      ⟨364, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_15 :
    pcp044_odBoxOk 4
      ⟨365, 366, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_16 :
    pcp044_odBoxOk 4
      ⟨366, 367, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_17 :
    pcp044_odBoxOk 4
      ⟨734, 735, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_18 :
    pcp044_odBoxOk 4
      ⟨5880, 5881, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s0_19 :
    pcp044_odBoxOk 4
      ⟨5881, 5882, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
def pcp044_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 14, 5, true⟩, ⟨81, 82, 16, 43, 11, 1, true⟩, ⟨82, 83, 16, 43, 11, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 10, 1, false⟩,
   ⟨177, 178, 32, 43, 10, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 11, 1, false⟩,
   ⟨181, 182, 32, 43, 12, 1, false⟩, ⟨364, 365, 64, 43, 11, 1, false⟩,
   ⟨365, 366, 64, 43, 12, 1, false⟩, ⟨366, 367, 64, 43, 13, 1, false⟩,
   ⟨734, 735, 128, 43, 14, 1, false⟩, ⟨5880, 5881, 1024, 49, 14, 1, false⟩,
   ⟨5881, 5882, 1024, 49, 17, 1, false⟩]
theorem pcp044_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 4 48 1 5882 1024 80 16 pcp044_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od4_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 4
        80 16 5882 1024) :=
  pcp044_oddSeg 4 80 16 (by decide) 5882 1024 (by decide)
    pcp044_od4_s0_boxes rfl pcp044_od4_s0_ok

theorem pcp044_od4_s1_0 :
    pcp044_odBoxOk 4
      ⟨3301, 3302, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_1 :
    pcp044_odBoxOk 4
      ⟨1651, 1652, 256, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_2 :
    pcp044_odBoxOk 4
      ⟨826, 827, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_3 :
    pcp044_odBoxOk 4
      ⟨827, 829, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_4 :
    pcp044_odBoxOk 4
      ⟨829, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_5 :
    pcp044_odBoxOk 4
      ⟨831, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_6 :
    pcp044_odBoxOk 4
      ⟨835, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_7 :
    pcp044_odBoxOk 4
      ⟨839, 843, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_8 :
    pcp044_odBoxOk 4
      ⟨843, 847, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_9 :
    pcp044_odBoxOk 4
      ⟨847, 851, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_10 :
    pcp044_odBoxOk 4
      ⟨851, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_11 :
    pcp044_odBoxOk 4
      ⟨855, 863, 128, 42, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_12 :
    pcp044_odBoxOk 4
      ⟨863, 871, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_13 :
    pcp044_odBoxOk 4
      ⟨871, 879, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_14 :
    pcp044_odBoxOk 4
      ⟨879, 887, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_15 :
    pcp044_odBoxOk 4
      ⟨887, 895, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_16 :
    pcp044_odBoxOk 4
      ⟨895, 903, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_17 :
    pcp044_odBoxOk 4
      ⟨903, 911, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_18 :
    pcp044_odBoxOk 4
      ⟨911, 919, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_19 :
    pcp044_odBoxOk 4
      ⟨919, 927, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_20 :
    pcp044_odBoxOk 4
      ⟨927, 935, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_21 :
    pcp044_odBoxOk 4
      ⟨935, 943, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_22 :
    pcp044_odBoxOk 4
      ⟨943, 951, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_23 :
    pcp044_odBoxOk 4
      ⟨951, 959, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_24 :
    pcp044_odBoxOk 4
      ⟨959, 967, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_25 :
    pcp044_odBoxOk 4
      ⟨967, 975, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_26 :
    pcp044_odBoxOk 4
      ⟨975, 983, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_27 :
    pcp044_odBoxOk 4
      ⟨983, 991, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_28 :
    pcp044_odBoxOk 4
      ⟨991, 999, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_29 :
    pcp044_odBoxOk 4
      ⟨999, 1007, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_30 :
    pcp044_odBoxOk 4
      ⟨1007, 1015, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_31 :
    pcp044_odBoxOk 4
      ⟨1015, 1023, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_32 :
    pcp044_odBoxOk 4
      ⟨1023, 1039, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_33 :
    pcp044_odBoxOk 4
      ⟨1039, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_34 :
    pcp044_odBoxOk 4
      ⟨1055, 1071, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_35 :
    pcp044_odBoxOk 4
      ⟨1071, 1087, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_36 :
    pcp044_odBoxOk 4
      ⟨1087, 1103, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_37 :
    pcp044_odBoxOk 4
      ⟨1103, 1119, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_38 :
    pcp044_odBoxOk 4
      ⟨1119, 1135, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_39 :
    pcp044_odBoxOk 4
      ⟨1135, 1151, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_40 :
    pcp044_odBoxOk 4
      ⟨1151, 1167, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_41 :
    pcp044_odBoxOk 4
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_42 :
    pcp044_odBoxOk 4
      ⟨1183, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_43 :
    pcp044_odBoxOk 4
      ⟨1199, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_44 :
    pcp044_odBoxOk 4
      ⟨1215, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_45 :
    pcp044_odBoxOk 4
      ⟨1231, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_46 :
    pcp044_odBoxOk 4
      ⟨1247, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_47 :
    pcp044_odBoxOk 4
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_48 :
    pcp044_odBoxOk 4
      ⟨1279, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_49 :
    pcp044_odBoxOk 4
      ⟨1295, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_50 :
    pcp044_odBoxOk 4
      ⟨1311, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_51 :
    pcp044_odBoxOk 4
      ⟨1327, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_52 :
    pcp044_odBoxOk 4
      ⟨1343, 1359, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_53 :
    pcp044_odBoxOk 4
      ⟨1359, 1375, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_54 :
    pcp044_odBoxOk 4
      ⟨1375, 1391, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_55 :
    pcp044_odBoxOk 4
      ⟨1391, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_56 :
    pcp044_odBoxOk 4
      ⟨1407, 1423, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_57 :
    pcp044_odBoxOk 4
      ⟨1423, 1439, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_58 :
    pcp044_odBoxOk 4
      ⟨1439, 1455, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_59 :
    pcp044_odBoxOk 4
      ⟨1455, 1471, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_60 :
    pcp044_odBoxOk 4
      ⟨1471, 1487, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_61 :
    pcp044_odBoxOk 4
      ⟨1487, 1503, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_62 :
    pcp044_odBoxOk 4
      ⟨1503, 1519, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_63 :
    pcp044_odBoxOk 4
      ⟨1519, 1535, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_64 :
    pcp044_odBoxOk 4
      ⟨1535, 1551, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_65 :
    pcp044_odBoxOk 4
      ⟨1551, 1567, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_66 :
    pcp044_odBoxOk 4
      ⟨1567, 1583, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_67 :
    pcp044_odBoxOk 4
      ⟨1583, 1599, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_68 :
    pcp044_odBoxOk 4
      ⟨1599, 1615, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_69 :
    pcp044_odBoxOk 4
      ⟨1615, 1647, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_70 :
    pcp044_odBoxOk 4
      ⟨1647, 1679, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_71 :
    pcp044_odBoxOk 4
      ⟨1679, 1711, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_72 :
    pcp044_odBoxOk 4
      ⟨1711, 1743, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_73 :
    pcp044_odBoxOk 4
      ⟨1743, 1775, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_74 :
    pcp044_odBoxOk 4
      ⟨1775, 1807, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_75 :
    pcp044_odBoxOk 4
      ⟨1807, 1839, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_76 :
    pcp044_odBoxOk 4
      ⟨1839, 1871, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_77 :
    pcp044_odBoxOk 4
      ⟨1871, 1903, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_78 :
    pcp044_odBoxOk 4
      ⟨1903, 1935, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_79 :
    pcp044_odBoxOk 4
      ⟨1935, 1967, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_80 :
    pcp044_odBoxOk 4
      ⟨1967, 1999, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_81 :
    pcp044_odBoxOk 4
      ⟨1999, 2031, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_82 :
    pcp044_odBoxOk 4
      ⟨2031, 2063, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_83 :
    pcp044_odBoxOk 4
      ⟨2063, 2095, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_84 :
    pcp044_odBoxOk 4
      ⟨2095, 2127, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_85 :
    pcp044_odBoxOk 4
      ⟨2127, 2159, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_86 :
    pcp044_odBoxOk 4
      ⟨2159, 2223, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_87 :
    pcp044_odBoxOk 4
      ⟨2223, 2287, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_88 :
    pcp044_odBoxOk 4
      ⟨2287, 2351, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_89 :
    pcp044_odBoxOk 4
      ⟨2351, 2415, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_90 :
    pcp044_odBoxOk 4
      ⟨2415, 2479, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_91 :
    pcp044_odBoxOk 4
      ⟨2479, 2543, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_92 :
    pcp044_odBoxOk 4
      ⟨2543, 2607, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_93 :
    pcp044_odBoxOk 4
      ⟨2607, 2671, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_94 :
    pcp044_odBoxOk 4
      ⟨2671, 2735, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_95 :
    pcp044_odBoxOk 4
      ⟨2735, 2799, 128, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_96 :
    pcp044_odBoxOk 4
      ⟨2799, 2863, 128, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_97 :
    pcp044_odBoxOk 4
      ⟨2863, 2927, 128, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_98 :
    pcp044_odBoxOk 4
      ⟨2927, 2991, 128, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_99 :
    pcp044_odBoxOk 4
      ⟨2991, 3055, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_100 :
    pcp044_odBoxOk 4
      ⟨3055, 3119, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_101 :
    pcp044_odBoxOk 4
      ⟨3119, 3247, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_102 :
    pcp044_odBoxOk 4
      ⟨3247, 3375, 128, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_103 :
    pcp044_odBoxOk 4
      ⟨3375, 3503, 128, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_104 :
    pcp044_odBoxOk 4
      ⟨3503, 3631, 128, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_105 :
    pcp044_odBoxOk 4
      ⟨3631, 3759, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_106 :
    pcp044_odBoxOk 4
      ⟨3759, 3887, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_107 :
    pcp044_odBoxOk 4
      ⟨3887, 4015, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_108 :
    pcp044_odBoxOk 4
      ⟨4015, 4143, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_109 :
    pcp044_odBoxOk 4
      ⟨4143, 4271, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_110 :
    pcp044_odBoxOk 4
      ⟨4271, 4399, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_111 :
    pcp044_odBoxOk 4
      ⟨4399, 4527, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_112 :
    pcp044_odBoxOk 4
      ⟨4527, 4655, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_113 :
    pcp044_odBoxOk 4
      ⟨4655, 4783, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_114 :
    pcp044_odBoxOk 4
      ⟨4783, 4911, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_115 :
    pcp044_odBoxOk 4
      ⟨4911, 5039, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_116 :
    pcp044_odBoxOk 4
      ⟨5039, 5295, 128, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_117 :
    pcp044_odBoxOk 4
      ⟨5295, 5551, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_118 :
    pcp044_odBoxOk 4
      ⟨5551, 5807, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_119 :
    pcp044_odBoxOk 4
      ⟨11614, 11951, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od4_s1_120 :
    pcp044_odBoxOk 4
      ⟨11951, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp044_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3301, 3302, 512, 48, 13, 1, false⟩, ⟨1651, 1652, 256, 48, 12, 1, false⟩,
   ⟨826, 827, 128, 42, 12, 1, false⟩, ⟨827, 829, 128, 42, 12, 1, false⟩,
   ⟨829, 831, 128, 42, 11, 1, false⟩, ⟨831, 835, 128, 42, 12, 1, false⟩,
   ⟨835, 839, 128, 42, 11, 1, false⟩, ⟨839, 843, 128, 42, 10, 1, false⟩,
   ⟨843, 847, 128, 42, 10, 1, false⟩, ⟨847, 851, 128, 42, 9, 1, false⟩,
   ⟨851, 855, 128, 42, 9, 1, false⟩, ⟨855, 863, 128, 42, 13, 2, false⟩,
   ⟨863, 871, 128, 42, 11, 1, false⟩, ⟨871, 879, 128, 42, 9, 1, false⟩,
   ⟨879, 887, 128, 42, 9, 1, false⟩, ⟨887, 895, 128, 42, 9, 1, false⟩,
   ⟨895, 903, 128, 42, 9, 1, false⟩, ⟨903, 911, 128, 41, 9, 1, false⟩,
   ⟨911, 919, 128, 41, 9, 1, false⟩, ⟨919, 927, 128, 41, 8, 1, false⟩,
   ⟨927, 935, 128, 41, 8, 1, false⟩, ⟨935, 943, 128, 41, 8, 1, false⟩,
   ⟨943, 951, 128, 41, 8, 1, false⟩, ⟨951, 959, 128, 41, 7, 1, false⟩,
   ⟨959, 967, 128, 41, 7, 1, false⟩, ⟨967, 975, 128, 41, 7, 1, false⟩,
   ⟨975, 983, 128, 41, 7, 1, false⟩, ⟨983, 991, 128, 41, 7, 1, false⟩,
   ⟨991, 999, 128, 41, 7, 1, false⟩, ⟨999, 1007, 128, 41, 7, 1, false⟩,
   ⟨1007, 1015, 128, 41, 7, 1, false⟩, ⟨1015, 1023, 128, 41, 7, 1, false⟩,
   ⟨1023, 1039, 128, 41, 13, 1, false⟩, ⟨1039, 1055, 128, 40, 9, 1, false⟩,
   ⟨1055, 1071, 128, 40, 9, 1, false⟩, ⟨1071, 1087, 128, 40, 9, 1, false⟩,
   ⟨1087, 1103, 128, 40, 9, 1, false⟩, ⟨1103, 1119, 128, 40, 9, 1, false⟩,
   ⟨1119, 1135, 128, 40, 8, 1, false⟩, ⟨1135, 1151, 128, 40, 8, 1, false⟩,
   ⟨1151, 1167, 128, 40, 8, 1, false⟩, ⟨1167, 1183, 128, 39, 7, 1, false⟩,
   ⟨1183, 1199, 128, 39, 7, 1, false⟩, ⟨1199, 1215, 128, 39, 7, 1, false⟩,
   ⟨1215, 1231, 128, 39, 7, 1, false⟩, ⟨1231, 1247, 128, 39, 7, 1, false⟩,
   ⟨1247, 1263, 128, 39, 7, 1, false⟩, ⟨1263, 1279, 128, 39, 7, 1, false⟩,
   ⟨1279, 1295, 128, 39, 7, 1, false⟩, ⟨1295, 1311, 128, 38, 7, 1, false⟩,
   ⟨1311, 1327, 128, 38, 7, 1, false⟩, ⟨1327, 1343, 128, 38, 7, 1, false⟩,
   ⟨1343, 1359, 128, 38, 7, 1, false⟩, ⟨1359, 1375, 128, 38, 7, 1, false⟩,
   ⟨1375, 1391, 128, 38, 7, 1, false⟩, ⟨1391, 1407, 128, 38, 7, 1, false⟩,
   ⟨1407, 1423, 128, 38, 7, 1, false⟩, ⟨1423, 1439, 128, 37, 7, 1, false⟩,
   ⟨1439, 1455, 128, 37, 6, 1, false⟩, ⟨1455, 1471, 128, 37, 6, 1, false⟩]
def pcp044_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨1471, 1487, 128, 37, 6, 1, false⟩, ⟨1487, 1503, 128, 37, 6, 1, false⟩,
   ⟨1503, 1519, 128, 37, 5, 1, false⟩, ⟨1519, 1535, 128, 37, 5, 1, false⟩,
   ⟨1535, 1551, 128, 37, 5, 1, false⟩, ⟨1551, 1567, 128, 36, 5, 1, false⟩,
   ⟨1567, 1583, 128, 36, 5, 1, false⟩, ⟨1583, 1599, 128, 36, 5, 1, false⟩,
   ⟨1599, 1615, 128, 36, 5, 1, false⟩, ⟨1615, 1647, 128, 36, 8, 1, false⟩,
   ⟨1647, 1679, 128, 36, 7, 1, false⟩, ⟨1679, 1711, 128, 35, 7, 1, false⟩,
   ⟨1711, 1743, 128, 35, 6, 1, false⟩, ⟨1743, 1775, 128, 35, 6, 1, false⟩,
   ⟨1775, 1807, 128, 35, 5, 1, false⟩, ⟨1807, 1839, 128, 34, 5, 1, false⟩,
   ⟨1839, 1871, 128, 34, 5, 1, false⟩, ⟨1871, 1903, 128, 34, 5, 1, false⟩,
   ⟨1903, 1935, 128, 34, 5, 1, false⟩, ⟨1935, 1967, 128, 33, 5, 1, false⟩,
   ⟨1967, 1999, 128, 33, 5, 1, false⟩, ⟨1999, 2031, 128, 33, 5, 1, false⟩,
   ⟨2031, 2063, 128, 33, 5, 1, false⟩, ⟨2063, 2095, 128, 32, 5, 1, false⟩,
   ⟨2095, 2127, 128, 32, 5, 1, false⟩, ⟨2127, 2159, 128, 32, 5, 1, false⟩,
   ⟨2159, 2223, 128, 32, 7, 1, false⟩, ⟨2223, 2287, 128, 31, 6, 1, false⟩,
   ⟨2287, 2351, 128, 31, 5, 1, false⟩, ⟨2351, 2415, 128, 30, 5, 1, false⟩,
   ⟨2415, 2479, 128, 30, 5, 1, false⟩, ⟨2479, 2543, 128, 29, 5, 1, false⟩,
   ⟨2543, 2607, 128, 29, 5, 1, false⟩, ⟨2607, 2671, 128, 28, 5, 1, false⟩,
   ⟨2671, 2735, 128, 28, 5, 1, false⟩, ⟨2735, 2799, 128, 27, 5, 1, false⟩,
   ⟨2799, 2863, 128, 27, 4, 1, false⟩, ⟨2863, 2927, 128, 26, 4, 1, false⟩,
   ⟨2927, 2991, 128, 26, 4, 1, false⟩, ⟨2991, 3055, 128, 25, 5, 0, false⟩,
   ⟨3055, 3119, 128, 25, 5, 0, false⟩, ⟨3119, 3247, 128, 24, 7, 1, false⟩,
   ⟨3247, 3375, 128, 23, 5, 1, false⟩, ⟨3375, 3503, 128, 22, 5, 1, false⟩,
   ⟨3503, 3631, 128, 21, 7, 0, false⟩, ⟨3631, 3759, 128, 20, 5, 0, false⟩,
   ⟨3759, 3887, 128, 19, 5, 0, false⟩, ⟨3887, 4015, 128, 18, 5, 0, false⟩,
   ⟨4015, 4143, 128, 17, 5, 0, false⟩, ⟨4143, 4271, 128, 16, 5, 0, false⟩,
   ⟨4271, 4399, 128, 15, 5, 0, false⟩, ⟨4399, 4527, 128, 14, 4, 0, false⟩,
   ⟨4527, 4655, 128, 13, 4, 0, false⟩, ⟨4655, 4783, 128, 12, 4, 0, false⟩,
   ⟨4783, 4911, 128, 11, 4, 0, false⟩, ⟨4911, 5039, 128, 10, 4, 0, false⟩,
   ⟨5039, 5295, 128, 9, 6, 1, false⟩, ⟨5295, 5551, 128, 7, 5, 0, false⟩,
   ⟨5551, 5807, 128, 5, 5, 0, false⟩, ⟨11614, 11951, 256, 3, 3, 0, false⟩]
def pcp044_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨11951, 12288, 256, 2, 2, 0, false⟩]
def pcp044_od4_s1_boxes : List OddFastBox :=
  pcp044_od4_s1_boxes_c0 ++ pcp044_od4_s1_boxes_c1 ++ pcp044_od4_s1_boxes_c2
private theorem pcp044_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 4 48 1 12288 256
      1471 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 4 48 1 12288 256
      3301 512 (pcp044_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_59 <|
  hr
private theorem pcp044_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 4 48 1 12288 256
      11951 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 4 48 1 12288 256
      1471 128 (pcp044_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_119 <|
  hr
private theorem pcp044_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 4 48 1 12288 256
      11951 256 pcp044_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od4_s1_120 <|
  checkOddSegFast_nil (by decide)
theorem pcp044_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 4 48 1 12288 256
      3301 512 pcp044_od4_s1_boxes = true :=
  pcp044_od4_s1_ok_s0 <|
  pcp044_od4_s1_ok_s1 <|
  pcp044_od4_s1_ok_last

theorem pcp044_od4_s1 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 4
        3301 512 12288 256) :=
  pcp044_oddSeg 4 3301 512 (by decide) 12288 256 (by decide)
    pcp044_od4_s1_boxes rfl pcp044_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
