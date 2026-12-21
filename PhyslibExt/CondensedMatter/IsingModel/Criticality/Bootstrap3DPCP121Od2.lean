/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP121Core

/-!
# Parent Odd Continuum Chunk 2 for `[2057/4000,103/200]x[1089/800,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp121_od2_s0_0 :
    pcp121_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_1 :
    pcp121_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_2 :
    pcp121_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_3 :
    pcp121_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_4 :
    pcp121_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_5 :
    pcp121_odBoxOk 2
      ⟨54, 55, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_6 :
    pcp121_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_7 :
    pcp121_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_8 :
    pcp121_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_9 :
    pcp121_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_10 :
    pcp121_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_11 :
    pcp121_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_12 :
    pcp121_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_13 :
    pcp121_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_14 :
    pcp121_odBoxOk 2
      ⟨230, 231, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_15 :
    pcp121_odBoxOk 2
      ⟨231, 232, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_16 :
    pcp121_odBoxOk 2
      ⟨464, 465, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_17 :
    pcp121_odBoxOk 2
      ⟨465, 466, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_18 :
    pcp121_odBoxOk 2
      ⟨466, 467, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_19 :
    pcp121_odBoxOk 2
      ⟨467, 468, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_20 :
    pcp121_odBoxOk 2
      ⟨936, 937, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_21 :
    pcp121_odBoxOk 2
      ⟨937, 938, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_22 :
    pcp121_odBoxOk 2
      ⟨938, 939, 256, 51, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s0_23 :
    pcp121_odBoxOk 2
      ⟨3756, 3757, 1024, 51, 18, 2, false⟩ = true := by
  decide +kernel
def pcp121_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 11, 1, true⟩, ⟨53, 54, 16, 45, 13, 1, true⟩, ⟨54, 55, 16, 45, 14, 4, true⟩,
   ⟨110, 111, 32, 45, 12, 1, true⟩, ⟨111, 112, 32, 45, 13, 1, true⟩,
   ⟨224, 225, 64, 45, 12, 1, false⟩, ⟨225, 226, 64, 45, 13, 1, false⟩,
   ⟨226, 227, 64, 45, 13, 1, false⟩, ⟨227, 228, 64, 45, 13, 1, false⟩,
   ⟨228, 229, 64, 45, 13, 1, false⟩, ⟨229, 230, 64, 45, 13, 1, false⟩,
   ⟨230, 231, 64, 45, 14, 1, false⟩, ⟨231, 232, 64, 45, 15, 1, false⟩,
   ⟨464, 465, 128, 45, 14, 1, false⟩, ⟨465, 466, 128, 45, 14, 1, false⟩,
   ⟨466, 467, 128, 45, 15, 1, false⟩, ⟨467, 468, 128, 45, 15, 1, false⟩,
   ⟨936, 937, 256, 51, 15, 1, false⟩, ⟨937, 938, 256, 51, 16, 1, false⟩,
   ⟨938, 939, 256, 51, 18, 2, false⟩, ⟨3756, 3757, 1024, 51, 18, 2, false⟩]
theorem pcp121_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 2 48 1 3757 1024 24 8 pcp121_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od2_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 2
        24 8 3757 1024) :=
  pcp121_oddSeg 2 24 8 (by decide) 3757 1024 (by decide)
    pcp121_od2_s0_boxes rfl pcp121_od2_s0_ok

theorem pcp121_od2_s1_0 :
    pcp121_odBoxOk 2
      ⟨4621, 4622, 1024, 50, 19, 2, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_1 :
    pcp121_odBoxOk 2
      ⟨2311, 2312, 512, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_2 :
    pcp121_odBoxOk 2
      ⟨1156, 1157, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_3 :
    pcp121_odBoxOk 2
      ⟨1157, 1159, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_4 :
    pcp121_odBoxOk 2
      ⟨1159, 1161, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_5 :
    pcp121_odBoxOk 2
      ⟨1161, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_6 :
    pcp121_odBoxOk 2
      ⟨1163, 1167, 256, 44, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_7 :
    pcp121_odBoxOk 2
      ⟨1167, 1171, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_8 :
    pcp121_odBoxOk 2
      ⟨1171, 1175, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_9 :
    pcp121_odBoxOk 2
      ⟨1175, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_10 :
    pcp121_odBoxOk 2
      ⟨1179, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_11 :
    pcp121_odBoxOk 2
      ⟨1183, 1187, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_12 :
    pcp121_odBoxOk 2
      ⟨1187, 1191, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_13 :
    pcp121_odBoxOk 2
      ⟨1191, 1195, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_14 :
    pcp121_odBoxOk 2
      ⟨1195, 1199, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_15 :
    pcp121_odBoxOk 2
      ⟨1199, 1207, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_16 :
    pcp121_odBoxOk 2
      ⟨1207, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_17 :
    pcp121_odBoxOk 2
      ⟨1215, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_18 :
    pcp121_odBoxOk 2
      ⟨1223, 1231, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_19 :
    pcp121_odBoxOk 2
      ⟨1231, 1239, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_20 :
    pcp121_odBoxOk 2
      ⟨1239, 1247, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_21 :
    pcp121_odBoxOk 2
      ⟨1247, 1255, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_22 :
    pcp121_odBoxOk 2
      ⟨1255, 1263, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_23 :
    pcp121_odBoxOk 2
      ⟨1263, 1271, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_24 :
    pcp121_odBoxOk 2
      ⟨1271, 1279, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_25 :
    pcp121_odBoxOk 2
      ⟨1279, 1287, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_26 :
    pcp121_odBoxOk 2
      ⟨1287, 1295, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_27 :
    pcp121_odBoxOk 2
      ⟨1295, 1303, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_28 :
    pcp121_odBoxOk 2
      ⟨1303, 1311, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_29 :
    pcp121_odBoxOk 2
      ⟨1311, 1319, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_30 :
    pcp121_odBoxOk 2
      ⟨1319, 1327, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_31 :
    pcp121_odBoxOk 2
      ⟨1327, 1343, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_32 :
    pcp121_odBoxOk 2
      ⟨1343, 1359, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_33 :
    pcp121_odBoxOk 2
      ⟨1359, 1375, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_34 :
    pcp121_odBoxOk 2
      ⟨1375, 1391, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_35 :
    pcp121_odBoxOk 2
      ⟨1391, 1407, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_36 :
    pcp121_odBoxOk 2
      ⟨1407, 1423, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_37 :
    pcp121_odBoxOk 2
      ⟨1423, 1439, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_38 :
    pcp121_odBoxOk 2
      ⟨1439, 1455, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_39 :
    pcp121_odBoxOk 2
      ⟨1455, 1471, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_40 :
    pcp121_odBoxOk 2
      ⟨1471, 1487, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_41 :
    pcp121_odBoxOk 2
      ⟨1487, 1503, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_42 :
    pcp121_odBoxOk 2
      ⟨1503, 1519, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_43 :
    pcp121_odBoxOk 2
      ⟨1519, 1535, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_44 :
    pcp121_odBoxOk 2
      ⟨1535, 1551, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_45 :
    pcp121_odBoxOk 2
      ⟨1551, 1567, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_46 :
    pcp121_odBoxOk 2
      ⟨1567, 1583, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_47 :
    pcp121_odBoxOk 2
      ⟨1583, 1599, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_48 :
    pcp121_odBoxOk 2
      ⟨1599, 1615, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_49 :
    pcp121_odBoxOk 2
      ⟨1615, 1631, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_50 :
    pcp121_odBoxOk 2
      ⟨1631, 1647, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_51 :
    pcp121_odBoxOk 2
      ⟨1647, 1663, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_52 :
    pcp121_odBoxOk 2
      ⟨1663, 1679, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_53 :
    pcp121_odBoxOk 2
      ⟨1679, 1695, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_54 :
    pcp121_odBoxOk 2
      ⟨1695, 1711, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_55 :
    pcp121_odBoxOk 2
      ⟨1711, 1727, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_56 :
    pcp121_odBoxOk 2
      ⟨1727, 1743, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_57 :
    pcp121_odBoxOk 2
      ⟨1743, 1759, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_58 :
    pcp121_odBoxOk 2
      ⟨1759, 1775, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_59 :
    pcp121_odBoxOk 2
      ⟨1775, 1791, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_60 :
    pcp121_odBoxOk 2
      ⟨1791, 1807, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_61 :
    pcp121_odBoxOk 2
      ⟨1807, 1823, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_62 :
    pcp121_odBoxOk 2
      ⟨1823, 1855, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_63 :
    pcp121_odBoxOk 2
      ⟨1855, 1887, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_64 :
    pcp121_odBoxOk 2
      ⟨1887, 1919, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_65 :
    pcp121_odBoxOk 2
      ⟨1919, 1951, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_66 :
    pcp121_odBoxOk 2
      ⟨1951, 1983, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_67 :
    pcp121_odBoxOk 2
      ⟨1983, 2015, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_68 :
    pcp121_odBoxOk 2
      ⟨2015, 2047, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_69 :
    pcp121_odBoxOk 2
      ⟨2047, 2079, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_70 :
    pcp121_odBoxOk 2
      ⟨2079, 2111, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_71 :
    pcp121_odBoxOk 2
      ⟨2111, 2143, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_72 :
    pcp121_odBoxOk 2
      ⟨2143, 2175, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_73 :
    pcp121_odBoxOk 2
      ⟨2175, 2207, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_74 :
    pcp121_odBoxOk 2
      ⟨2207, 2239, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_75 :
    pcp121_odBoxOk 2
      ⟨2239, 2271, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_76 :
    pcp121_odBoxOk 2
      ⟨2271, 2303, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_77 :
    pcp121_odBoxOk 2
      ⟨2303, 2335, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_78 :
    pcp121_odBoxOk 2
      ⟨2335, 2367, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_79 :
    pcp121_odBoxOk 2
      ⟨2367, 2399, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_80 :
    pcp121_odBoxOk 2
      ⟨2399, 2431, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_81 :
    pcp121_odBoxOk 2
      ⟨2431, 2463, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_82 :
    pcp121_odBoxOk 2
      ⟨2463, 2495, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_83 :
    pcp121_odBoxOk 2
      ⟨2495, 2559, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_84 :
    pcp121_odBoxOk 2
      ⟨2559, 2623, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_85 :
    pcp121_odBoxOk 2
      ⟨2623, 2687, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_86 :
    pcp121_odBoxOk 2
      ⟨2687, 2751, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_87 :
    pcp121_odBoxOk 2
      ⟨2751, 2815, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_88 :
    pcp121_odBoxOk 2
      ⟨2815, 2879, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_89 :
    pcp121_odBoxOk 2
      ⟨2879, 2943, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_90 :
    pcp121_odBoxOk 2
      ⟨2943, 3007, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_91 :
    pcp121_odBoxOk 2
      ⟨3007, 3071, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_92 :
    pcp121_odBoxOk 2
      ⟨3071, 3135, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_93 :
    pcp121_odBoxOk 2
      ⟨3135, 3199, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_94 :
    pcp121_odBoxOk 2
      ⟨3199, 3263, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_95 :
    pcp121_odBoxOk 2
      ⟨3263, 3327, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_96 :
    pcp121_odBoxOk 2
      ⟨3327, 3391, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_97 :
    pcp121_odBoxOk 2
      ⟨3391, 3519, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_98 :
    pcp121_odBoxOk 2
      ⟨3519, 3647, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_99 :
    pcp121_odBoxOk 2
      ⟨3647, 3775, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_100 :
    pcp121_odBoxOk 2
      ⟨3775, 3903, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_101 :
    pcp121_odBoxOk 2
      ⟨3903, 4031, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_102 :
    pcp121_odBoxOk 2
      ⟨4031, 4159, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_103 :
    pcp121_odBoxOk 2
      ⟨4159, 4287, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_104 :
    pcp121_odBoxOk 2
      ⟨4287, 4415, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_105 :
    pcp121_odBoxOk 2
      ⟨4415, 4543, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_106 :
    pcp121_odBoxOk 2
      ⟨4543, 4671, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_107 :
    pcp121_odBoxOk 2
      ⟨4671, 4799, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_108 :
    pcp121_odBoxOk 2
      ⟨4799, 4927, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_109 :
    pcp121_odBoxOk 2
      ⟨4927, 5183, 256, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_110 :
    pcp121_odBoxOk 2
      ⟨5183, 5439, 256, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_111 :
    pcp121_odBoxOk 2
      ⟨5439, 5695, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_112 :
    pcp121_odBoxOk 2
      ⟨5695, 5951, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_113 :
    pcp121_odBoxOk 2
      ⟨5951, 6207, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_114 :
    pcp121_odBoxOk 2
      ⟨6207, 6463, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_115 :
    pcp121_odBoxOk 2
      ⟨6463, 6719, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_116 :
    pcp121_odBoxOk 2
      ⟨6719, 6975, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_117 :
    pcp121_odBoxOk 2
      ⟨6975, 7231, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_118 :
    pcp121_odBoxOk 2
      ⟨7231, 7487, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_119 :
    pcp121_odBoxOk 2
      ⟨7487, 7743, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_120 :
    pcp121_odBoxOk 2
      ⟨7743, 8255, 256, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_121 :
    pcp121_odBoxOk 2
      ⟨8255, 8767, 256, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_122 :
    pcp121_odBoxOk 2
      ⟨8767, 9279, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_123 :
    pcp121_odBoxOk 2
      ⟨9279, 9791, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_124 :
    pcp121_odBoxOk 2
      ⟨9791, 10303, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_125 :
    pcp121_odBoxOk 2
      ⟨10303, 10815, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_126 :
    pcp121_odBoxOk 2
      ⟨10815, 11327, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_127 :
    pcp121_odBoxOk 2
      ⟨22654, 23615, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od2_s1_128 :
    pcp121_odBoxOk 2
      ⟨23615, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp121_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨4621, 4622, 1024, 50, 19, 2, false⟩, ⟨2311, 2312, 512, 50, 17, 2, false⟩,
   ⟨1156, 1157, 256, 50, 17, 1, false⟩, ⟨1157, 1159, 256, 44, 17, 1, false⟩,
   ⟨1159, 1161, 256, 44, 15, 1, false⟩, ⟨1161, 1163, 256, 44, 14, 1, false⟩,
   ⟨1163, 1167, 256, 44, 16, 2, false⟩, ⟨1167, 1171, 256, 44, 15, 1, false⟩,
   ⟨1171, 1175, 256, 44, 13, 1, false⟩, ⟨1175, 1179, 256, 44, 13, 1, false⟩,
   ⟨1179, 1183, 256, 44, 13, 1, false⟩, ⟨1183, 1187, 256, 44, 13, 1, false⟩,
   ⟨1187, 1191, 256, 44, 13, 1, false⟩, ⟨1191, 1195, 256, 44, 12, 1, false⟩,
   ⟨1195, 1199, 256, 44, 12, 1, false⟩, ⟨1199, 1207, 256, 44, 15, 1, false⟩,
   ⟨1207, 1215, 256, 44, 13, 1, false⟩, ⟨1215, 1223, 256, 44, 13, 1, false⟩,
   ⟨1223, 1231, 256, 44, 12, 1, false⟩, ⟨1231, 1239, 256, 44, 12, 1, false⟩,
   ⟨1239, 1247, 256, 44, 11, 1, false⟩, ⟨1247, 1255, 256, 44, 11, 1, false⟩,
   ⟨1255, 1263, 256, 44, 11, 1, false⟩, ⟨1263, 1271, 256, 44, 11, 1, false⟩,
   ⟨1271, 1279, 256, 44, 11, 1, false⟩, ⟨1279, 1287, 256, 44, 11, 1, false⟩,
   ⟨1287, 1295, 256, 43, 11, 1, false⟩, ⟨1295, 1303, 256, 43, 11, 1, false⟩,
   ⟨1303, 1311, 256, 43, 10, 1, false⟩, ⟨1311, 1319, 256, 43, 10, 1, false⟩,
   ⟨1319, 1327, 256, 43, 10, 1, false⟩, ⟨1327, 1343, 256, 43, 13, 1, false⟩,
   ⟨1343, 1359, 256, 43, 12, 1, false⟩, ⟨1359, 1375, 256, 43, 11, 1, false⟩,
   ⟨1375, 1391, 256, 43, 11, 1, false⟩, ⟨1391, 1407, 256, 43, 11, 1, false⟩,
   ⟨1407, 1423, 256, 43, 10, 1, false⟩, ⟨1423, 1439, 256, 43, 10, 1, false⟩,
   ⟨1439, 1455, 256, 43, 10, 1, false⟩, ⟨1455, 1471, 256, 43, 10, 1, false⟩,
   ⟨1471, 1487, 256, 43, 9, 1, false⟩, ⟨1487, 1503, 256, 43, 9, 1, false⟩,
   ⟨1503, 1519, 256, 43, 9, 1, false⟩, ⟨1519, 1535, 256, 43, 9, 1, false⟩,
   ⟨1535, 1551, 256, 43, 9, 1, false⟩, ⟨1551, 1567, 256, 42, 9, 1, false⟩,
   ⟨1567, 1583, 256, 42, 9, 1, false⟩, ⟨1583, 1599, 256, 42, 9, 1, false⟩,
   ⟨1599, 1615, 256, 42, 9, 1, false⟩, ⟨1615, 1631, 256, 42, 9, 1, false⟩,
   ⟨1631, 1647, 256, 42, 9, 1, false⟩, ⟨1647, 1663, 256, 42, 9, 1, false⟩,
   ⟨1663, 1679, 256, 42, 9, 1, false⟩, ⟨1679, 1695, 256, 42, 9, 1, false⟩,
   ⟨1695, 1711, 256, 42, 8, 1, false⟩, ⟨1711, 1727, 256, 42, 8, 1, false⟩,
   ⟨1727, 1743, 256, 42, 8, 1, false⟩, ⟨1743, 1759, 256, 42, 8, 1, false⟩,
   ⟨1759, 1775, 256, 42, 8, 1, false⟩, ⟨1775, 1791, 256, 42, 8, 1, false⟩]
def pcp121_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨1791, 1807, 256, 42, 8, 1, false⟩, ⟨1807, 1823, 256, 41, 8, 1, false⟩,
   ⟨1823, 1855, 256, 41, 11, 1, false⟩, ⟨1855, 1887, 256, 41, 10, 1, false⟩,
   ⟨1887, 1919, 256, 41, 9, 1, false⟩, ⟨1919, 1951, 256, 41, 9, 1, false⟩,
   ⟨1951, 1983, 256, 41, 9, 1, false⟩, ⟨1983, 2015, 256, 41, 9, 1, false⟩,
   ⟨2015, 2047, 256, 41, 8, 1, false⟩, ⟨2047, 2079, 256, 41, 8, 1, false⟩,
   ⟨2079, 2111, 256, 40, 8, 1, false⟩, ⟨2111, 2143, 256, 40, 7, 1, false⟩,
   ⟨2143, 2175, 256, 40, 7, 1, false⟩, ⟨2175, 2207, 256, 40, 7, 1, false⟩,
   ⟨2207, 2239, 256, 40, 7, 1, false⟩, ⟨2239, 2271, 256, 40, 7, 1, false⟩,
   ⟨2271, 2303, 256, 40, 7, 1, false⟩, ⟨2303, 2335, 256, 40, 7, 1, false⟩,
   ⟨2335, 2367, 256, 39, 7, 1, false⟩, ⟨2367, 2399, 256, 39, 7, 1, false⟩,
   ⟨2399, 2431, 256, 39, 7, 1, false⟩, ⟨2431, 2463, 256, 39, 6, 1, false⟩,
   ⟨2463, 2495, 256, 39, 6, 1, false⟩, ⟨2495, 2559, 256, 39, 9, 1, false⟩,
   ⟨2559, 2623, 256, 39, 8, 1, false⟩, ⟨2623, 2687, 256, 38, 7, 1, false⟩,
   ⟨2687, 2751, 256, 38, 7, 1, false⟩, ⟨2751, 2815, 256, 38, 7, 1, false⟩,
   ⟨2815, 2879, 256, 38, 6, 1, false⟩, ⟨2879, 2943, 256, 37, 6, 1, false⟩,
   ⟨2943, 3007, 256, 37, 6, 1, false⟩, ⟨3007, 3071, 256, 37, 5, 1, false⟩,
   ⟨3071, 3135, 256, 37, 5, 1, false⟩, ⟨3135, 3199, 256, 36, 5, 1, false⟩,
   ⟨3199, 3263, 256, 36, 5, 1, false⟩, ⟨3263, 3327, 256, 36, 5, 1, false⟩,
   ⟨3327, 3391, 256, 36, 5, 1, false⟩, ⟨3391, 3519, 256, 35, 7, 1, false⟩,
   ⟨3519, 3647, 256, 35, 7, 1, false⟩, ⟨3647, 3775, 256, 34, 6, 1, false⟩,
   ⟨3775, 3903, 256, 34, 5, 1, false⟩, ⟨3903, 4031, 256, 33, 5, 1, false⟩,
   ⟨4031, 4159, 256, 33, 5, 1, false⟩, ⟨4159, 4287, 256, 32, 5, 1, false⟩,
   ⟨4287, 4415, 256, 32, 5, 1, false⟩, ⟨4415, 4543, 256, 31, 7, 0, false⟩,
   ⟨4543, 4671, 256, 31, 5, 0, false⟩, ⟨4671, 4799, 256, 30, 5, 0, false⟩,
   ⟨4799, 4927, 256, 30, 5, 0, false⟩, ⟨4927, 5183, 256, 29, 7, 1, false⟩,
   ⟨5183, 5439, 256, 28, 6, 1, false⟩, ⟨5439, 5695, 256, 27, 6, 0, false⟩,
   ⟨5695, 5951, 256, 26, 5, 0, false⟩, ⟨5951, 6207, 256, 25, 5, 0, false⟩,
   ⟨6207, 6463, 256, 24, 5, 0, false⟩, ⟨6463, 6719, 256, 23, 5, 0, false⟩,
   ⟨6719, 6975, 256, 22, 4, 0, false⟩, ⟨6975, 7231, 256, 21, 4, 0, false⟩,
   ⟨7231, 7487, 256, 20, 4, 0, false⟩, ⟨7487, 7743, 256, 19, 4, 0, false⟩]
def pcp121_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨7743, 8255, 256, 18, 7, 1, false⟩, ⟨8255, 8767, 256, 16, 6, 0, false⟩,
   ⟨8767, 9279, 256, 14, 5, 0, false⟩, ⟨9279, 9791, 256, 12, 5, 0, false⟩,
   ⟨9791, 10303, 256, 10, 5, 0, false⟩, ⟨10303, 10815, 256, 8, 5, 0, false⟩,
   ⟨10815, 11327, 256, 6, 4, 0, false⟩, ⟨22654, 23615, 512, 4, 4, 0, false⟩,
   ⟨23615, 24576, 512, 2, 2, 0, false⟩]
def pcp121_od2_s1_boxes : List OddFastBox :=
  pcp121_od2_s1_boxes_c0 ++ pcp121_od2_s1_boxes_c1 ++ pcp121_od2_s1_boxes_c2
private theorem pcp121_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 2 48 1 24576 512
      1791 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 2 48 1 24576 512
      4621 1024 (pcp121_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_59 <|
  hr
private theorem pcp121_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 2 48 1 24576 512
      7743 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 2 48 1 24576 512
      1791 256 (pcp121_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_119 <|
  hr
private theorem pcp121_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 2 48 1 24576 512
      7743 256 pcp121_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od2_s1_128 <|
  checkOddSegFast_nil (by decide)
theorem pcp121_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 2 48 1 24576 512
      4621 1024 pcp121_od2_s1_boxes = true :=
  pcp121_od2_s1_ok_s0 <|
  pcp121_od2_s1_ok_s1 <|
  pcp121_od2_s1_ok_last

theorem pcp121_od2_s1 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 2
        4621 1024 24576 512) :=
  pcp121_oddSeg 2 4621 1024 (by decide) 24576 512 (by decide)
    pcp121_od2_s1_boxes rfl pcp121_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
