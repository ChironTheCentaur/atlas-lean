/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od3_s0_0 :
    pcp000_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_1 :
    pcp000_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_2 :
    pcp000_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_3 :
    pcp000_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_4 :
    pcp000_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_5 :
    pcp000_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_6 :
    pcp000_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_7 :
    pcp000_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_8 :
    pcp000_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_9 :
    pcp000_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_10 :
    pcp000_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_11 :
    pcp000_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_12 :
    pcp000_odBoxOk 3
      ⟨281, 283, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_13 :
    pcp000_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_14 :
    pcp000_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_15 :
    pcp000_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_16 :
    pcp000_odBoxOk 3
      ⟨286, 287, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_17 :
    pcp000_odBoxOk 3
      ⟨287, 288, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_18 :
    pcp000_odBoxOk 3
      ⟨1152, 1153, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_19 :
    pcp000_odBoxOk 3
      ⟨4612, 4613, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s0_20 :
    pcp000_odBoxOk 3
      ⟨4613, 4614, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
def pcp000_od3_s0_boxes : List OddFastBox :=
  [⟨257, 259, 64, 44, 14, 4, true⟩, ⟨259, 261, 64, 44, 14, 1, true⟩,
   ⟨261, 263, 64, 44, 13, 1, true⟩, ⟨263, 265, 64, 44, 12, 1, true⟩,
   ⟨265, 267, 64, 44, 12, 1, true⟩, ⟨267, 269, 64, 44, 12, 1, true⟩,
   ⟨269, 271, 64, 44, 12, 1, true⟩, ⟨271, 273, 64, 44, 13, 1, true⟩,
   ⟨273, 275, 64, 44, 13, 1, true⟩, ⟨275, 277, 64, 44, 13, 1, true⟩,
   ⟨277, 279, 64, 44, 14, 1, true⟩, ⟨279, 281, 64, 44, 14, 1, true⟩,
   ⟨281, 283, 64, 44, 16, 4, true⟩, ⟨283, 284, 64, 44, 14, 1, true⟩,
   ⟨284, 285, 64, 44, 14, 1, true⟩, ⟨285, 286, 64, 44, 14, 1, true⟩,
   ⟨286, 287, 64, 44, 16, 1, true⟩, ⟨287, 288, 64, 44, 16, 4, true⟩,
   ⟨1152, 1153, 256, 50, 18, 1, false⟩, ⟨4612, 4613, 1024, 50, 16, 1, false⟩,
   ⟨4613, 4614, 1024, 50, 18, 1, false⟩]
theorem pcp000_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 3 48 1 4614 1024 257 64 pcp000_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od3_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 3
        257 64 4614 1024) :=
  pcp000_oddSeg 3 257 64 (by decide) 4614 1024 (by decide)
    pcp000_od3_s0_boxes rfl pcp000_od3_s0_ok

theorem pcp000_od3_s1_0 :
    pcp000_odBoxOk 3
      ⟨2451, 2452, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_1 :
    pcp000_odBoxOk 3
      ⟨1226, 1227, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_2 :
    pcp000_odBoxOk 3
      ⟨1227, 1229, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_3 :
    pcp000_odBoxOk 3
      ⟨1229, 1231, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_4 :
    pcp000_odBoxOk 3
      ⟨1231, 1233, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_5 :
    pcp000_odBoxOk 3
      ⟨1233, 1235, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_6 :
    pcp000_odBoxOk 3
      ⟨1235, 1239, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_7 :
    pcp000_odBoxOk 3
      ⟨1239, 1243, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_8 :
    pcp000_odBoxOk 3
      ⟨1243, 1247, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_9 :
    pcp000_odBoxOk 3
      ⟨1247, 1251, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_10 :
    pcp000_odBoxOk 3
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_11 :
    pcp000_odBoxOk 3
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_12 :
    pcp000_odBoxOk 3
      ⟨1259, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_13 :
    pcp000_odBoxOk 3
      ⟨1263, 1267, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_14 :
    pcp000_odBoxOk 3
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_15 :
    pcp000_odBoxOk 3
      ⟨1271, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_16 :
    pcp000_odBoxOk 3
      ⟨1275, 1279, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_17 :
    pcp000_odBoxOk 3
      ⟨1279, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_18 :
    pcp000_odBoxOk 3
      ⟨1283, 1287, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_19 :
    pcp000_odBoxOk 3
      ⟨1287, 1295, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_20 :
    pcp000_odBoxOk 3
      ⟨1295, 1303, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_21 :
    pcp000_odBoxOk 3
      ⟨1303, 1311, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_22 :
    pcp000_odBoxOk 3
      ⟨1311, 1319, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_23 :
    pcp000_odBoxOk 3
      ⟨1319, 1327, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_24 :
    pcp000_odBoxOk 3
      ⟨1327, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_25 :
    pcp000_odBoxOk 3
      ⟨1335, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_26 :
    pcp000_odBoxOk 3
      ⟨1343, 1351, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_27 :
    pcp000_odBoxOk 3
      ⟨1351, 1359, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_28 :
    pcp000_odBoxOk 3
      ⟨1359, 1367, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_29 :
    pcp000_odBoxOk 3
      ⟨1367, 1375, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_30 :
    pcp000_odBoxOk 3
      ⟨1375, 1383, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_31 :
    pcp000_odBoxOk 3
      ⟨1383, 1391, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_32 :
    pcp000_odBoxOk 3
      ⟨1391, 1399, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_33 :
    pcp000_odBoxOk 3
      ⟨1399, 1407, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_34 :
    pcp000_odBoxOk 3
      ⟨1407, 1415, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_35 :
    pcp000_odBoxOk 3
      ⟨1415, 1423, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_36 :
    pcp000_odBoxOk 3
      ⟨1423, 1431, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_37 :
    pcp000_odBoxOk 3
      ⟨1431, 1439, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_38 :
    pcp000_odBoxOk 3
      ⟨1439, 1447, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_39 :
    pcp000_odBoxOk 3
      ⟨1447, 1455, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_40 :
    pcp000_odBoxOk 3
      ⟨1455, 1463, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_41 :
    pcp000_odBoxOk 3
      ⟨1463, 1471, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_42 :
    pcp000_odBoxOk 3
      ⟨1471, 1479, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_43 :
    pcp000_odBoxOk 3
      ⟨1479, 1483, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_44 :
    pcp000_odBoxOk 3
      ⟨1483, 1487, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_45 :
    pcp000_odBoxOk 3
      ⟨1487, 1491, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_46 :
    pcp000_odBoxOk 3
      ⟨1491, 1495, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_47 :
    pcp000_odBoxOk 3
      ⟨1495, 1499, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_48 :
    pcp000_odBoxOk 3
      ⟨1499, 1503, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_49 :
    pcp000_odBoxOk 3
      ⟨1503, 1507, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_50 :
    pcp000_odBoxOk 3
      ⟨1507, 1511, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_51 :
    pcp000_odBoxOk 3
      ⟨1511, 1515, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_52 :
    pcp000_odBoxOk 3
      ⟨1515, 1519, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_53 :
    pcp000_odBoxOk 3
      ⟨1519, 1523, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_54 :
    pcp000_odBoxOk 3
      ⟨1523, 1527, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_55 :
    pcp000_odBoxOk 3
      ⟨1527, 1531, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_56 :
    pcp000_odBoxOk 3
      ⟨1531, 1535, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_57 :
    pcp000_odBoxOk 3
      ⟨1535, 1539, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_58 :
    pcp000_odBoxOk 3
      ⟨1539, 1543, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_59 :
    pcp000_odBoxOk 3
      ⟨1543, 1545, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_60 :
    pcp000_odBoxOk 3
      ⟨1545, 1547, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_61 :
    pcp000_odBoxOk 3
      ⟨1547, 1549, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_62 :
    pcp000_odBoxOk 3
      ⟨1549, 1551, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_63 :
    pcp000_odBoxOk 3
      ⟨1551, 1553, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_64 :
    pcp000_odBoxOk 3
      ⟨1553, 1555, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_65 :
    pcp000_odBoxOk 3
      ⟨1555, 1557, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_66 :
    pcp000_odBoxOk 3
      ⟨1557, 1559, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_67 :
    pcp000_odBoxOk 3
      ⟨1559, 1561, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_68 :
    pcp000_odBoxOk 3
      ⟨1561, 1563, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_69 :
    pcp000_odBoxOk 3
      ⟨1563, 1565, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_70 :
    pcp000_odBoxOk 3
      ⟨1565, 1567, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_71 :
    pcp000_odBoxOk 3
      ⟨1567, 1569, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_72 :
    pcp000_odBoxOk 3
      ⟨1569, 1571, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_73 :
    pcp000_odBoxOk 3
      ⟨1571, 1573, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_74 :
    pcp000_odBoxOk 3
      ⟨1573, 1575, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_75 :
    pcp000_odBoxOk 3
      ⟨1575, 1577, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_76 :
    pcp000_odBoxOk 3
      ⟨1577, 1579, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_77 :
    pcp000_odBoxOk 3
      ⟨1579, 1583, 256, 42, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_78 :
    pcp000_odBoxOk 3
      ⟨1583, 1587, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_79 :
    pcp000_odBoxOk 3
      ⟨1587, 1591, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_80 :
    pcp000_odBoxOk 3
      ⟨1591, 1595, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_81 :
    pcp000_odBoxOk 3
      ⟨1595, 1599, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_82 :
    pcp000_odBoxOk 3
      ⟨1599, 1603, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_83 :
    pcp000_odBoxOk 3
      ⟨1603, 1607, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_84 :
    pcp000_odBoxOk 3
      ⟨1607, 1611, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_85 :
    pcp000_odBoxOk 3
      ⟨1611, 1615, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_86 :
    pcp000_odBoxOk 3
      ⟨1615, 1619, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_87 :
    pcp000_odBoxOk 3
      ⟨1619, 1623, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_88 :
    pcp000_odBoxOk 3
      ⟨1623, 1631, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_89 :
    pcp000_odBoxOk 3
      ⟨1631, 1639, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_90 :
    pcp000_odBoxOk 3
      ⟨1639, 1647, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_91 :
    pcp000_odBoxOk 3
      ⟨1647, 1655, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_92 :
    pcp000_odBoxOk 3
      ⟨1655, 1663, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_93 :
    pcp000_odBoxOk 3
      ⟨1663, 1671, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_94 :
    pcp000_odBoxOk 3
      ⟨1671, 1679, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_95 :
    pcp000_odBoxOk 3
      ⟨1679, 1687, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_96 :
    pcp000_odBoxOk 3
      ⟨1687, 1695, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_97 :
    pcp000_odBoxOk 3
      ⟨1695, 1703, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_98 :
    pcp000_odBoxOk 3
      ⟨1703, 1711, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_99 :
    pcp000_odBoxOk 3
      ⟨1711, 1719, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_100 :
    pcp000_odBoxOk 3
      ⟨1719, 1735, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_101 :
    pcp000_odBoxOk 3
      ⟨1735, 1751, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_102 :
    pcp000_odBoxOk 3
      ⟨1751, 1767, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_103 :
    pcp000_odBoxOk 3
      ⟨1767, 1783, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_104 :
    pcp000_odBoxOk 3
      ⟨1783, 1799, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_105 :
    pcp000_odBoxOk 3
      ⟨1799, 1815, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_106 :
    pcp000_odBoxOk 3
      ⟨1815, 1831, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_107 :
    pcp000_odBoxOk 3
      ⟨1831, 1847, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_108 :
    pcp000_odBoxOk 3
      ⟨1847, 1863, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_109 :
    pcp000_odBoxOk 3
      ⟨1863, 1879, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_110 :
    pcp000_odBoxOk 3
      ⟨1879, 1895, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_111 :
    pcp000_odBoxOk 3
      ⟨1895, 1911, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_112 :
    pcp000_odBoxOk 3
      ⟨1911, 1927, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_113 :
    pcp000_odBoxOk 3
      ⟨1927, 1943, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_114 :
    pcp000_odBoxOk 3
      ⟨1943, 1975, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_115 :
    pcp000_odBoxOk 3
      ⟨1975, 2007, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_116 :
    pcp000_odBoxOk 3
      ⟨2007, 2039, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_117 :
    pcp000_odBoxOk 3
      ⟨2039, 2071, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_118 :
    pcp000_odBoxOk 3
      ⟨2071, 2103, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_119 :
    pcp000_odBoxOk 3
      ⟨2103, 2135, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_120 :
    pcp000_odBoxOk 3
      ⟨2135, 2167, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_121 :
    pcp000_odBoxOk 3
      ⟨2167, 2199, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_122 :
    pcp000_odBoxOk 3
      ⟨2199, 2231, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_123 :
    pcp000_odBoxOk 3
      ⟨2231, 2263, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_124 :
    pcp000_odBoxOk 3
      ⟨2263, 2295, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_125 :
    pcp000_odBoxOk 3
      ⟨2295, 2327, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_126 :
    pcp000_odBoxOk 3
      ⟨2327, 2359, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_127 :
    pcp000_odBoxOk 3
      ⟨2359, 2391, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_128 :
    pcp000_odBoxOk 3
      ⟨2391, 2423, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_129 :
    pcp000_odBoxOk 3
      ⟨2423, 2487, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_130 :
    pcp000_odBoxOk 3
      ⟨2487, 2551, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_131 :
    pcp000_odBoxOk 3
      ⟨2551, 2615, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_132 :
    pcp000_odBoxOk 3
      ⟨2615, 2679, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_133 :
    pcp000_odBoxOk 3
      ⟨2679, 2743, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_134 :
    pcp000_odBoxOk 3
      ⟨2743, 2807, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_135 :
    pcp000_odBoxOk 3
      ⟨2807, 2871, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_136 :
    pcp000_odBoxOk 3
      ⟨2871, 2935, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_137 :
    pcp000_odBoxOk 3
      ⟨2935, 2999, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_138 :
    pcp000_odBoxOk 3
      ⟨2999, 3063, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_139 :
    pcp000_odBoxOk 3
      ⟨3063, 3127, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_140 :
    pcp000_odBoxOk 3
      ⟨3127, 3191, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_141 :
    pcp000_odBoxOk 3
      ⟨3191, 3255, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_142 :
    pcp000_odBoxOk 3
      ⟨3255, 3383, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_143 :
    pcp000_odBoxOk 3
      ⟨3383, 3511, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_144 :
    pcp000_odBoxOk 3
      ⟨3511, 3639, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_145 :
    pcp000_odBoxOk 3
      ⟨3639, 3767, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_146 :
    pcp000_odBoxOk 3
      ⟨3767, 3895, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_147 :
    pcp000_odBoxOk 3
      ⟨3895, 4023, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_148 :
    pcp000_odBoxOk 3
      ⟨4023, 4151, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_149 :
    pcp000_odBoxOk 3
      ⟨4151, 4279, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_150 :
    pcp000_odBoxOk 3
      ⟨4279, 4407, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_151 :
    pcp000_odBoxOk 3
      ⟨4407, 4535, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_152 :
    pcp000_odBoxOk 3
      ⟨4535, 4663, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_153 :
    pcp000_odBoxOk 3
      ⟨4663, 4919, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_154 :
    pcp000_odBoxOk 3
      ⟨4919, 5175, 256, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_155 :
    pcp000_odBoxOk 3
      ⟨5175, 5431, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_156 :
    pcp000_odBoxOk 3
      ⟨5431, 5687, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_157 :
    pcp000_odBoxOk 3
      ⟨5687, 5943, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_158 :
    pcp000_odBoxOk 3
      ⟨5943, 6199, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_159 :
    pcp000_odBoxOk 3
      ⟨6199, 6455, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_160 :
    pcp000_odBoxOk 3
      ⟨6455, 6711, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_161 :
    pcp000_odBoxOk 3
      ⟨6711, 6967, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_162 :
    pcp000_odBoxOk 3
      ⟨6967, 7223, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_163 :
    pcp000_odBoxOk 3
      ⟨7223, 7735, 256, 20, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_164 :
    pcp000_odBoxOk 3
      ⟨7735, 8247, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_165 :
    pcp000_odBoxOk 3
      ⟨8247, 8759, 256, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_166 :
    pcp000_odBoxOk 3
      ⟨8759, 9271, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_167 :
    pcp000_odBoxOk 3
      ⟨9271, 9783, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_168 :
    pcp000_odBoxOk 3
      ⟨9783, 10295, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_169 :
    pcp000_odBoxOk 3
      ⟨10295, 10807, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_170 :
    pcp000_odBoxOk 3
      ⟨10807, 11319, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_171 :
    pcp000_odBoxOk 3
      ⟨22638, 23607, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od3_s1_172 :
    pcp000_odBoxOk 3
      ⟨23607, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2451, 2452, 512, 50, 14, 1, false⟩, ⟨1226, 1227, 256, 50, 15, 1, false⟩,
   ⟨1227, 1229, 256, 44, 15, 1, false⟩, ⟨1229, 1231, 256, 44, 14, 1, false⟩,
   ⟨1231, 1233, 256, 44, 14, 1, false⟩, ⟨1233, 1235, 256, 44, 14, 1, false⟩,
   ⟨1235, 1239, 256, 44, 16, 1, false⟩, ⟨1239, 1243, 256, 44, 14, 1, false⟩,
   ⟨1243, 1247, 256, 44, 14, 1, false⟩, ⟨1247, 1251, 256, 44, 14, 1, false⟩,
   ⟨1251, 1255, 256, 44, 13, 1, false⟩, ⟨1255, 1259, 256, 44, 13, 1, false⟩,
   ⟨1259, 1263, 256, 44, 13, 1, false⟩, ⟨1263, 1267, 256, 44, 13, 1, false⟩,
   ⟨1267, 1271, 256, 44, 12, 1, false⟩, ⟨1271, 1275, 256, 44, 12, 1, false⟩,
   ⟨1275, 1279, 256, 44, 12, 1, false⟩, ⟨1279, 1283, 256, 44, 12, 1, false⟩,
   ⟨1283, 1287, 256, 43, 12, 1, false⟩, ⟨1287, 1295, 256, 43, 14, 1, false⟩,
   ⟨1295, 1303, 256, 43, 14, 1, false⟩, ⟨1303, 1311, 256, 43, 13, 1, false⟩,
   ⟨1311, 1319, 256, 43, 13, 1, false⟩, ⟨1319, 1327, 256, 43, 13, 1, false⟩,
   ⟨1327, 1335, 256, 43, 12, 1, false⟩, ⟨1335, 1343, 256, 43, 12, 1, false⟩,
   ⟨1343, 1351, 256, 43, 12, 1, false⟩, ⟨1351, 1359, 256, 43, 12, 1, false⟩,
   ⟨1359, 1367, 256, 43, 12, 1, false⟩, ⟨1367, 1375, 256, 43, 12, 1, false⟩,
   ⟨1375, 1383, 256, 43, 12, 1, false⟩, ⟨1383, 1391, 256, 43, 12, 1, false⟩,
   ⟨1391, 1399, 256, 43, 12, 1, false⟩, ⟨1399, 1407, 256, 43, 12, 1, false⟩,
   ⟨1407, 1415, 256, 43, 12, 1, false⟩, ⟨1415, 1423, 256, 43, 12, 1, false⟩,
   ⟨1423, 1431, 256, 43, 12, 1, false⟩, ⟨1431, 1439, 256, 43, 12, 1, false⟩,
   ⟨1439, 1447, 256, 43, 12, 1, false⟩, ⟨1447, 1455, 256, 43, 13, 1, false⟩,
   ⟨1455, 1463, 256, 43, 13, 1, false⟩, ⟨1463, 1471, 256, 43, 14, 1, false⟩,
   ⟨1471, 1479, 256, 43, 14, 1, false⟩, ⟨1479, 1483, 256, 43, 12, 1, false⟩,
   ⟨1483, 1487, 256, 43, 12, 1, false⟩, ⟨1487, 1491, 256, 43, 12, 1, false⟩,
   ⟨1491, 1495, 256, 43, 12, 1, false⟩, ⟨1495, 1499, 256, 43, 12, 1, false⟩,
   ⟨1499, 1503, 256, 43, 12, 1, false⟩, ⟨1503, 1507, 256, 43, 12, 1, false⟩,
   ⟨1507, 1511, 256, 43, 12, 1, false⟩, ⟨1511, 1515, 256, 43, 13, 1, false⟩,
   ⟨1515, 1519, 256, 43, 13, 1, false⟩, ⟨1519, 1523, 256, 43, 13, 1, false⟩,
   ⟨1523, 1527, 256, 43, 14, 1, false⟩, ⟨1527, 1531, 256, 43, 14, 1, false⟩,
   ⟨1531, 1535, 256, 43, 14, 1, false⟩, ⟨1535, 1539, 256, 43, 14, 1, false⟩,
   ⟨1539, 1543, 256, 42, 16, 1, false⟩, ⟨1543, 1545, 256, 42, 14, 1, false⟩]
def pcp000_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨1545, 1547, 256, 42, 14, 1, false⟩, ⟨1547, 1549, 256, 42, 14, 1, false⟩,
   ⟨1549, 1551, 256, 42, 14, 1, false⟩, ⟨1551, 1553, 256, 42, 14, 1, false⟩,
   ⟨1553, 1555, 256, 42, 14, 1, false⟩, ⟨1555, 1557, 256, 42, 14, 1, false⟩,
   ⟨1557, 1559, 256, 42, 14, 1, false⟩, ⟨1559, 1561, 256, 42, 14, 1, false⟩,
   ⟨1561, 1563, 256, 42, 14, 1, false⟩, ⟨1563, 1565, 256, 42, 14, 1, false⟩,
   ⟨1565, 1567, 256, 42, 14, 1, false⟩, ⟨1567, 1569, 256, 42, 14, 1, false⟩,
   ⟨1569, 1571, 256, 42, 14, 1, false⟩, ⟨1571, 1573, 256, 42, 14, 1, false⟩,
   ⟨1573, 1575, 256, 42, 14, 1, false⟩, ⟨1575, 1577, 256, 42, 14, 1, false⟩,
   ⟨1577, 1579, 256, 42, 14, 1, false⟩, ⟨1579, 1583, 256, 42, 18, 1, false⟩,
   ⟨1583, 1587, 256, 42, 14, 1, false⟩, ⟨1587, 1591, 256, 42, 14, 1, false⟩,
   ⟨1591, 1595, 256, 42, 14, 1, false⟩, ⟨1595, 1599, 256, 42, 13, 1, false⟩,
   ⟨1599, 1603, 256, 42, 13, 1, false⟩, ⟨1603, 1607, 256, 42, 12, 1, false⟩,
   ⟨1607, 1611, 256, 42, 12, 1, false⟩, ⟨1611, 1615, 256, 42, 12, 1, false⟩,
   ⟨1615, 1619, 256, 42, 12, 1, false⟩, ⟨1619, 1623, 256, 42, 12, 1, false⟩,
   ⟨1623, 1631, 256, 42, 14, 1, false⟩, ⟨1631, 1639, 256, 42, 13, 1, false⟩,
   ⟨1639, 1647, 256, 42, 12, 1, false⟩, ⟨1647, 1655, 256, 42, 12, 1, false⟩,
   ⟨1655, 1663, 256, 42, 12, 1, false⟩, ⟨1663, 1671, 256, 42, 11, 1, false⟩,
   ⟨1671, 1679, 256, 42, 11, 1, false⟩, ⟨1679, 1687, 256, 42, 11, 1, false⟩,
   ⟨1687, 1695, 256, 42, 10, 1, false⟩, ⟨1695, 1703, 256, 42, 10, 1, false⟩,
   ⟨1703, 1711, 256, 42, 10, 1, false⟩, ⟨1711, 1719, 256, 42, 10, 1, false⟩,
   ⟨1719, 1735, 256, 42, 12, 1, false⟩, ⟨1735, 1751, 256, 42, 11, 1, false⟩,
   ⟨1751, 1767, 256, 42, 11, 1, false⟩, ⟨1767, 1783, 256, 42, 10, 1, false⟩,
   ⟨1783, 1799, 256, 42, 10, 1, false⟩, ⟨1799, 1815, 256, 41, 10, 1, false⟩,
   ⟨1815, 1831, 256, 41, 9, 1, false⟩, ⟨1831, 1847, 256, 41, 9, 1, false⟩,
   ⟨1847, 1863, 256, 41, 9, 1, false⟩, ⟨1863, 1879, 256, 41, 9, 1, false⟩,
   ⟨1879, 1895, 256, 41, 9, 1, false⟩, ⟨1895, 1911, 256, 41, 9, 1, false⟩,
   ⟨1911, 1927, 256, 41, 8, 1, false⟩, ⟨1927, 1943, 256, 41, 8, 1, false⟩,
   ⟨1943, 1975, 256, 41, 11, 1, false⟩, ⟨1975, 2007, 256, 41, 10, 1, false⟩,
   ⟨2007, 2039, 256, 41, 9, 1, false⟩, ⟨2039, 2071, 256, 41, 9, 1, false⟩,
   ⟨2071, 2103, 256, 40, 8, 1, false⟩, ⟨2103, 2135, 256, 40, 8, 1, false⟩]
def pcp000_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨2135, 2167, 256, 40, 8, 1, false⟩, ⟨2167, 2199, 256, 40, 8, 1, false⟩,
   ⟨2199, 2231, 256, 40, 7, 1, false⟩, ⟨2231, 2263, 256, 40, 7, 1, false⟩,
   ⟨2263, 2295, 256, 40, 7, 1, false⟩, ⟨2295, 2327, 256, 40, 7, 1, false⟩,
   ⟨2327, 2359, 256, 39, 7, 1, false⟩, ⟨2359, 2391, 256, 39, 7, 1, false⟩,
   ⟨2391, 2423, 256, 39, 7, 1, false⟩, ⟨2423, 2487, 256, 39, 9, 1, false⟩,
   ⟨2487, 2551, 256, 39, 8, 1, false⟩, ⟨2551, 2615, 256, 39, 7, 1, false⟩,
   ⟨2615, 2679, 256, 38, 7, 1, false⟩, ⟨2679, 2743, 256, 38, 7, 1, false⟩,
   ⟨2743, 2807, 256, 38, 7, 1, false⟩, ⟨2807, 2871, 256, 38, 7, 1, false⟩,
   ⟨2871, 2935, 256, 37, 6, 1, false⟩, ⟨2935, 2999, 256, 37, 6, 1, false⟩,
   ⟨2999, 3063, 256, 37, 6, 1, false⟩, ⟨3063, 3127, 256, 37, 5, 1, false⟩,
   ⟨3127, 3191, 256, 36, 5, 1, false⟩, ⟨3191, 3255, 256, 36, 5, 1, false⟩,
   ⟨3255, 3383, 256, 36, 8, 1, false⟩, ⟨3383, 3511, 256, 35, 7, 1, false⟩,
   ⟨3511, 3639, 256, 35, 6, 1, false⟩, ⟨3639, 3767, 256, 34, 6, 1, false⟩,
   ⟨3767, 3895, 256, 34, 6, 1, false⟩, ⟨3895, 4023, 256, 33, 5, 1, false⟩,
   ⟨4023, 4151, 256, 33, 5, 1, false⟩, ⟨4151, 4279, 256, 32, 7, 0, false⟩,
   ⟨4279, 4407, 256, 32, 6, 0, false⟩, ⟨4407, 4535, 256, 31, 5, 0, false⟩,
   ⟨4535, 4663, 256, 31, 5, 0, false⟩, ⟨4663, 4919, 256, 30, 7, 1, false⟩,
   ⟨4919, 5175, 256, 29, 6, 1, false⟩, ⟨5175, 5431, 256, 28, 6, 0, false⟩,
   ⟨5431, 5687, 256, 27, 6, 0, false⟩, ⟨5687, 5943, 256, 26, 5, 0, false⟩,
   ⟨5943, 6199, 256, 25, 5, 0, false⟩, ⟨6199, 6455, 256, 24, 5, 0, false⟩,
   ⟨6455, 6711, 256, 23, 5, 0, false⟩, ⟨6711, 6967, 256, 22, 5, 0, false⟩,
   ⟨6967, 7223, 256, 21, 4, 0, false⟩, ⟨7223, 7735, 256, 20, 10, 0, false⟩,
   ⟨7735, 8247, 256, 18, 6, 0, false⟩, ⟨8247, 8759, 256, 16, 6, 0, false⟩,
   ⟨8759, 9271, 256, 14, 5, 0, false⟩, ⟨9271, 9783, 256, 12, 5, 0, false⟩,
   ⟨9783, 10295, 256, 10, 5, 0, false⟩, ⟨10295, 10807, 256, 8, 5, 0, false⟩,
   ⟨10807, 11319, 256, 6, 4, 0, false⟩, ⟨22638, 23607, 512, 4, 4, 0, false⟩,
   ⟨23607, 24576, 512, 2, 2, 0, false⟩]
def pcp000_od3_s1_boxes : List OddFastBox :=
  pcp000_od3_s1_boxes_c0 ++ pcp000_od3_s1_boxes_c1 ++ pcp000_od3_s1_boxes_c2
private theorem pcp000_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 3 48 1 24576 512
      1545 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 3 48 1 24576 512
      2451 512 (pcp000_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_59 <|
  hr
private theorem pcp000_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 3 48 1 24576 512
      2135 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 3 48 1 24576 512
      1545 256 (pcp000_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_119 <|
  hr
private theorem pcp000_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 3 48 1 24576 512
      2135 256 pcp000_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_171 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od3_s1_172 <|
  checkOddSegFast_nil (by decide)
theorem pcp000_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 3 48 1 24576 512
      2451 512 pcp000_od3_s1_boxes = true :=
  pcp000_od3_s1_ok_s0 <|
  pcp000_od3_s1_ok_s1 <|
  pcp000_od3_s1_ok_last

theorem pcp000_od3_s1 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 3
        2451 512 24576 512) :=
  pcp000_oddSeg 3 2451 512 (by decide) 24576 512 (by decide)
    pcp000_od3_s1_boxes rfl pcp000_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
