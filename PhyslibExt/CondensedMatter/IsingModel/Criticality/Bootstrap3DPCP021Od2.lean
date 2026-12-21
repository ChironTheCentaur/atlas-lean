/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP021Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[1377/1000,2759/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp021_od2_s0_0 :
    pcp021_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_1 :
    pcp021_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_2 :
    pcp021_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_3 :
    pcp021_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_4 :
    pcp021_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_5 :
    pcp021_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_6 :
    pcp021_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_7 :
    pcp021_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_8 :
    pcp021_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_9 :
    pcp021_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_10 :
    pcp021_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_11 :
    pcp021_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_12 :
    pcp021_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_13 :
    pcp021_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_14 :
    pcp021_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_15 :
    pcp021_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_16 :
    pcp021_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_17 :
    pcp021_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_18 :
    pcp021_odBoxOk 2
      ⟨234, 235, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_19 :
    pcp021_odBoxOk 2
      ⟨235, 236, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_20 :
    pcp021_odBoxOk 2
      ⟨472, 473, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_21 :
    pcp021_odBoxOk 2
      ⟨473, 474, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_22 :
    pcp021_odBoxOk 2
      ⟨474, 475, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_23 :
    pcp021_odBoxOk 2
      ⟨475, 476, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_24 :
    pcp021_odBoxOk 2
      ⟨952, 953, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_25 :
    pcp021_odBoxOk 2
      ⟨1906, 1907, 512, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s0_26 :
    pcp021_odBoxOk 2
      ⟨1907, 1908, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
def pcp021_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 12, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 11, 1, true⟩, ⟨53, 54, 16, 45, 12, 1, true⟩, ⟨54, 55, 16, 45, 13, 1, true⟩,
   ⟨110, 111, 32, 45, 12, 1, true⟩, ⟨111, 112, 32, 45, 12, 1, true⟩,
   ⟨224, 225, 64, 45, 12, 1, false⟩, ⟨225, 226, 64, 45, 12, 1, false⟩,
   ⟨226, 227, 64, 45, 12, 1, false⟩, ⟨227, 228, 64, 45, 12, 1, false⟩,
   ⟨228, 229, 64, 45, 12, 1, false⟩, ⟨229, 230, 64, 45, 12, 1, false⟩,
   ⟨230, 231, 64, 45, 13, 1, false⟩, ⟨231, 232, 64, 45, 13, 1, false⟩,
   ⟨232, 233, 64, 45, 13, 1, false⟩, ⟨233, 234, 64, 45, 13, 1, false⟩,
   ⟨234, 235, 64, 45, 14, 1, false⟩, ⟨235, 236, 64, 45, 15, 1, false⟩,
   ⟨472, 473, 128, 45, 14, 1, false⟩, ⟨473, 474, 128, 45, 14, 1, false⟩,
   ⟨474, 475, 128, 45, 15, 1, false⟩, ⟨475, 476, 128, 45, 16, 1, false⟩,
   ⟨952, 953, 256, 51, 15, 1, false⟩, ⟨1906, 1907, 512, 51, 16, 1, false⟩,
   ⟨1907, 1908, 512, 51, 18, 1, false⟩]
theorem pcp021_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 2 48 1 1908 512 24 8 pcp021_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od2_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 2
        24 8 1908 512) :=
  pcp021_oddSeg 2 24 8 (by decide) 1908 512 (by decide)
    pcp021_od2_s0_boxes rfl pcp021_od2_s0_ok

theorem pcp021_od2_s1_0 :
    pcp021_odBoxOk 2
      ⟨1302, 1303, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_1 :
    pcp021_odBoxOk 2
      ⟨1303, 1305, 256, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_2 :
    pcp021_odBoxOk 2
      ⟨1305, 1307, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_3 :
    pcp021_odBoxOk 2
      ⟨1307, 1309, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_4 :
    pcp021_odBoxOk 2
      ⟨1309, 1311, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_5 :
    pcp021_odBoxOk 2
      ⟨1311, 1313, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_6 :
    pcp021_odBoxOk 2
      ⟨1313, 1315, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_7 :
    pcp021_odBoxOk 2
      ⟨1315, 1319, 256, 43, 19, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_8 :
    pcp021_odBoxOk 2
      ⟨1319, 1323, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_9 :
    pcp021_odBoxOk 2
      ⟨1323, 1327, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_10 :
    pcp021_odBoxOk 2
      ⟨1327, 1331, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_11 :
    pcp021_odBoxOk 2
      ⟨1331, 1335, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_12 :
    pcp021_odBoxOk 2
      ⟨1335, 1339, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_13 :
    pcp021_odBoxOk 2
      ⟨1339, 1343, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_14 :
    pcp021_odBoxOk 2
      ⟨1343, 1347, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_15 :
    pcp021_odBoxOk 2
      ⟨1347, 1351, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_16 :
    pcp021_odBoxOk 2
      ⟨1351, 1355, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_17 :
    pcp021_odBoxOk 2
      ⟨1355, 1359, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_18 :
    pcp021_odBoxOk 2
      ⟨1359, 1363, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_19 :
    pcp021_odBoxOk 2
      ⟨1363, 1367, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_20 :
    pcp021_odBoxOk 2
      ⟨1367, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_21 :
    pcp021_odBoxOk 2
      ⟨1371, 1375, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_22 :
    pcp021_odBoxOk 2
      ⟨1375, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_23 :
    pcp021_odBoxOk 2
      ⟨1379, 1383, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_24 :
    pcp021_odBoxOk 2
      ⟨1383, 1387, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_25 :
    pcp021_odBoxOk 2
      ⟨1387, 1391, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_26 :
    pcp021_odBoxOk 2
      ⟨1391, 1395, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_27 :
    pcp021_odBoxOk 2
      ⟨1395, 1399, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_28 :
    pcp021_odBoxOk 2
      ⟨1399, 1403, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_29 :
    pcp021_odBoxOk 2
      ⟨1403, 1407, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_30 :
    pcp021_odBoxOk 2
      ⟨1407, 1411, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_31 :
    pcp021_odBoxOk 2
      ⟨1411, 1415, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_32 :
    pcp021_odBoxOk 2
      ⟨1415, 1419, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_33 :
    pcp021_odBoxOk 2
      ⟨1419, 1423, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_34 :
    pcp021_odBoxOk 2
      ⟨1423, 1427, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_35 :
    pcp021_odBoxOk 2
      ⟨1427, 1435, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_36 :
    pcp021_odBoxOk 2
      ⟨1435, 1443, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_37 :
    pcp021_odBoxOk 2
      ⟨1443, 1451, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_38 :
    pcp021_odBoxOk 2
      ⟨1451, 1459, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_39 :
    pcp021_odBoxOk 2
      ⟨1459, 1467, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_40 :
    pcp021_odBoxOk 2
      ⟨1467, 1475, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_41 :
    pcp021_odBoxOk 2
      ⟨1475, 1483, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_42 :
    pcp021_odBoxOk 2
      ⟨1483, 1491, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_43 :
    pcp021_odBoxOk 2
      ⟨1491, 1499, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_44 :
    pcp021_odBoxOk 2
      ⟨1499, 1507, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_45 :
    pcp021_odBoxOk 2
      ⟨1507, 1515, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_46 :
    pcp021_odBoxOk 2
      ⟨1515, 1523, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_47 :
    pcp021_odBoxOk 2
      ⟨1523, 1531, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_48 :
    pcp021_odBoxOk 2
      ⟨1531, 1539, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_49 :
    pcp021_odBoxOk 2
      ⟨1539, 1547, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_50 :
    pcp021_odBoxOk 2
      ⟨1547, 1555, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_51 :
    pcp021_odBoxOk 2
      ⟨1555, 1563, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_52 :
    pcp021_odBoxOk 2
      ⟨1563, 1571, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_53 :
    pcp021_odBoxOk 2
      ⟨1571, 1579, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_54 :
    pcp021_odBoxOk 2
      ⟨1579, 1583, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_55 :
    pcp021_odBoxOk 2
      ⟨1583, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_56 :
    pcp021_odBoxOk 2
      ⟨1587, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_57 :
    pcp021_odBoxOk 2
      ⟨1591, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_58 :
    pcp021_odBoxOk 2
      ⟨1595, 1599, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_59 :
    pcp021_odBoxOk 2
      ⟨1599, 1603, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_60 :
    pcp021_odBoxOk 2
      ⟨1603, 1607, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_61 :
    pcp021_odBoxOk 2
      ⟨1607, 1611, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_62 :
    pcp021_odBoxOk 2
      ⟨1611, 1615, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_63 :
    pcp021_odBoxOk 2
      ⟨1615, 1619, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_64 :
    pcp021_odBoxOk 2
      ⟨1619, 1623, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_65 :
    pcp021_odBoxOk 2
      ⟨1623, 1627, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_66 :
    pcp021_odBoxOk 2
      ⟨1627, 1631, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_67 :
    pcp021_odBoxOk 2
      ⟨1631, 1635, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_68 :
    pcp021_odBoxOk 2
      ⟨1635, 1639, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_69 :
    pcp021_odBoxOk 2
      ⟨1639, 1643, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_70 :
    pcp021_odBoxOk 2
      ⟨1643, 1647, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_71 :
    pcp021_odBoxOk 2
      ⟨1647, 1651, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_72 :
    pcp021_odBoxOk 2
      ⟨1651, 1655, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_73 :
    pcp021_odBoxOk 2
      ⟨1655, 1659, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_74 :
    pcp021_odBoxOk 2
      ⟨1659, 1663, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_75 :
    pcp021_odBoxOk 2
      ⟨1663, 1667, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_76 :
    pcp021_odBoxOk 2
      ⟨1667, 1671, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_77 :
    pcp021_odBoxOk 2
      ⟨1671, 1675, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_78 :
    pcp021_odBoxOk 2
      ⟨1675, 1679, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_79 :
    pcp021_odBoxOk 2
      ⟨1679, 1683, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_80 :
    pcp021_odBoxOk 2
      ⟨1683, 1687, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_81 :
    pcp021_odBoxOk 2
      ⟨1687, 1691, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_82 :
    pcp021_odBoxOk 2
      ⟨1691, 1695, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_83 :
    pcp021_odBoxOk 2
      ⟨1695, 1699, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_84 :
    pcp021_odBoxOk 2
      ⟨1699, 1703, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_85 :
    pcp021_odBoxOk 2
      ⟨1703, 1707, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_86 :
    pcp021_odBoxOk 2
      ⟨1707, 1711, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_87 :
    pcp021_odBoxOk 2
      ⟨1711, 1715, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_88 :
    pcp021_odBoxOk 2
      ⟨1715, 1719, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_89 :
    pcp021_odBoxOk 2
      ⟨1719, 1723, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_90 :
    pcp021_odBoxOk 2
      ⟨1723, 1727, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_91 :
    pcp021_odBoxOk 2
      ⟨1727, 1731, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_92 :
    pcp021_odBoxOk 2
      ⟨1731, 1735, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_93 :
    pcp021_odBoxOk 2
      ⟨1735, 1739, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_94 :
    pcp021_odBoxOk 2
      ⟨1739, 1743, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_95 :
    pcp021_odBoxOk 2
      ⟨1743, 1747, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_96 :
    pcp021_odBoxOk 2
      ⟨1747, 1755, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_97 :
    pcp021_odBoxOk 2
      ⟨1755, 1763, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_98 :
    pcp021_odBoxOk 2
      ⟨1763, 1771, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_99 :
    pcp021_odBoxOk 2
      ⟨1771, 1779, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_100 :
    pcp021_odBoxOk 2
      ⟨1779, 1787, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_101 :
    pcp021_odBoxOk 2
      ⟨1787, 1795, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_102 :
    pcp021_odBoxOk 2
      ⟨1795, 1803, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_103 :
    pcp021_odBoxOk 2
      ⟨1803, 1811, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_104 :
    pcp021_odBoxOk 2
      ⟨1811, 1819, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_105 :
    pcp021_odBoxOk 2
      ⟨1819, 1827, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_106 :
    pcp021_odBoxOk 2
      ⟨1827, 1835, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_107 :
    pcp021_odBoxOk 2
      ⟨1835, 1843, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_108 :
    pcp021_odBoxOk 2
      ⟨1843, 1851, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_109 :
    pcp021_odBoxOk 2
      ⟨1851, 1859, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_110 :
    pcp021_odBoxOk 2
      ⟨1859, 1867, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_111 :
    pcp021_odBoxOk 2
      ⟨1867, 1875, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_112 :
    pcp021_odBoxOk 2
      ⟨1875, 1883, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_113 :
    pcp021_odBoxOk 2
      ⟨1883, 1891, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_114 :
    pcp021_odBoxOk 2
      ⟨1891, 1899, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_115 :
    pcp021_odBoxOk 2
      ⟨1899, 1915, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_116 :
    pcp021_odBoxOk 2
      ⟨1915, 1931, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_117 :
    pcp021_odBoxOk 2
      ⟨1931, 1947, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_118 :
    pcp021_odBoxOk 2
      ⟨1947, 1963, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_119 :
    pcp021_odBoxOk 2
      ⟨1963, 1979, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_120 :
    pcp021_odBoxOk 2
      ⟨1979, 1995, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_121 :
    pcp021_odBoxOk 2
      ⟨1995, 2011, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_122 :
    pcp021_odBoxOk 2
      ⟨2011, 2027, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_123 :
    pcp021_odBoxOk 2
      ⟨2027, 2043, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_124 :
    pcp021_odBoxOk 2
      ⟨2043, 2059, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_125 :
    pcp021_odBoxOk 2
      ⟨2059, 2075, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_126 :
    pcp021_odBoxOk 2
      ⟨2075, 2091, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_127 :
    pcp021_odBoxOk 2
      ⟨2091, 2107, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_128 :
    pcp021_odBoxOk 2
      ⟨2107, 2123, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_129 :
    pcp021_odBoxOk 2
      ⟨2123, 2139, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_130 :
    pcp021_odBoxOk 2
      ⟨2139, 2155, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_131 :
    pcp021_odBoxOk 2
      ⟨2155, 2171, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_132 :
    pcp021_odBoxOk 2
      ⟨2171, 2203, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_133 :
    pcp021_odBoxOk 2
      ⟨2203, 2235, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_134 :
    pcp021_odBoxOk 2
      ⟨2235, 2267, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_135 :
    pcp021_odBoxOk 2
      ⟨2267, 2299, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_136 :
    pcp021_odBoxOk 2
      ⟨2299, 2331, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_137 :
    pcp021_odBoxOk 2
      ⟨2331, 2363, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_138 :
    pcp021_odBoxOk 2
      ⟨2363, 2395, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_139 :
    pcp021_odBoxOk 2
      ⟨2395, 2427, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_140 :
    pcp021_odBoxOk 2
      ⟨2427, 2459, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_141 :
    pcp021_odBoxOk 2
      ⟨2459, 2491, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_142 :
    pcp021_odBoxOk 2
      ⟨2491, 2523, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_143 :
    pcp021_odBoxOk 2
      ⟨2523, 2555, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_144 :
    pcp021_odBoxOk 2
      ⟨2555, 2587, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_145 :
    pcp021_odBoxOk 2
      ⟨2587, 2619, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_146 :
    pcp021_odBoxOk 2
      ⟨2619, 2651, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_147 :
    pcp021_odBoxOk 2
      ⟨2651, 2683, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_148 :
    pcp021_odBoxOk 2
      ⟨2683, 2747, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_149 :
    pcp021_odBoxOk 2
      ⟨2747, 2811, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_150 :
    pcp021_odBoxOk 2
      ⟨2811, 2875, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_151 :
    pcp021_odBoxOk 2
      ⟨2875, 2939, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_152 :
    pcp021_odBoxOk 2
      ⟨2939, 3003, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_153 :
    pcp021_odBoxOk 2
      ⟨3003, 3067, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_154 :
    pcp021_odBoxOk 2
      ⟨3067, 3131, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_155 :
    pcp021_odBoxOk 2
      ⟨3131, 3195, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_156 :
    pcp021_odBoxOk 2
      ⟨3195, 3259, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_157 :
    pcp021_odBoxOk 2
      ⟨3259, 3323, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_158 :
    pcp021_odBoxOk 2
      ⟨3323, 3387, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_159 :
    pcp021_odBoxOk 2
      ⟨3387, 3451, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_160 :
    pcp021_odBoxOk 2
      ⟨3451, 3515, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_161 :
    pcp021_odBoxOk 2
      ⟨3515, 3579, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_162 :
    pcp021_odBoxOk 2
      ⟨3579, 3643, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_163 :
    pcp021_odBoxOk 2
      ⟨3643, 3707, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_164 :
    pcp021_odBoxOk 2
      ⟨3707, 3835, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_165 :
    pcp021_odBoxOk 2
      ⟨3835, 3963, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_166 :
    pcp021_odBoxOk 2
      ⟨3963, 4091, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_167 :
    pcp021_odBoxOk 2
      ⟨4091, 4219, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_168 :
    pcp021_odBoxOk 2
      ⟨4219, 4347, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_169 :
    pcp021_odBoxOk 2
      ⟨4347, 4475, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_170 :
    pcp021_odBoxOk 2
      ⟨4475, 4603, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_171 :
    pcp021_odBoxOk 2
      ⟨4603, 4731, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_172 :
    pcp021_odBoxOk 2
      ⟨4731, 4859, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_173 :
    pcp021_odBoxOk 2
      ⟨4859, 4987, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_174 :
    pcp021_odBoxOk 2
      ⟨4987, 5115, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_175 :
    pcp021_odBoxOk 2
      ⟨5115, 5243, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_176 :
    pcp021_odBoxOk 2
      ⟨5243, 5371, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_177 :
    pcp021_odBoxOk 2
      ⟨5371, 5499, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_178 :
    pcp021_odBoxOk 2
      ⟨5499, 5627, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_179 :
    pcp021_odBoxOk 2
      ⟨5627, 5883, 256, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_180 :
    pcp021_odBoxOk 2
      ⟨5883, 6139, 256, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_181 :
    pcp021_odBoxOk 2
      ⟨6139, 6395, 256, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_182 :
    pcp021_odBoxOk 2
      ⟨6395, 6651, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_183 :
    pcp021_odBoxOk 2
      ⟨6651, 6907, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_184 :
    pcp021_odBoxOk 2
      ⟨6907, 7163, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_185 :
    pcp021_odBoxOk 2
      ⟨7163, 7419, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_186 :
    pcp021_odBoxOk 2
      ⟨7419, 7675, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_187 :
    pcp021_odBoxOk 2
      ⟨7675, 7931, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_188 :
    pcp021_odBoxOk 2
      ⟨7931, 8187, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_189 :
    pcp021_odBoxOk 2
      ⟨8187, 8443, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_190 :
    pcp021_odBoxOk 2
      ⟨8443, 8699, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_191 :
    pcp021_odBoxOk 2
      ⟨8699, 8955, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_192 :
    pcp021_odBoxOk 2
      ⟨8955, 9211, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_193 :
    pcp021_odBoxOk 2
      ⟨9211, 9467, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_194 :
    pcp021_odBoxOk 2
      ⟨9467, 9979, 256, 12, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_195 :
    pcp021_odBoxOk 2
      ⟨9979, 10491, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_196 :
    pcp021_odBoxOk 2
      ⟨10491, 11003, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_197 :
    pcp021_odBoxOk 2
      ⟨11003, 11515, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_198 :
    pcp021_odBoxOk 2
      ⟨23030, 23803, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od2_s1_199 :
    pcp021_odBoxOk 2
      ⟨23803, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨1302, 1303, 256, 49, 15, 1, false⟩, ⟨1303, 1305, 256, 43, 16, 1, false⟩,
   ⟨1305, 1307, 256, 43, 15, 1, false⟩, ⟨1307, 1309, 256, 43, 15, 1, false⟩,
   ⟨1309, 1311, 256, 43, 14, 1, false⟩, ⟨1311, 1313, 256, 43, 14, 1, false⟩,
   ⟨1313, 1315, 256, 43, 14, 1, false⟩, ⟨1315, 1319, 256, 43, 19, 1, false⟩,
   ⟨1319, 1323, 256, 43, 15, 1, false⟩, ⟨1323, 1327, 256, 43, 14, 1, false⟩,
   ⟨1327, 1331, 256, 43, 14, 1, false⟩, ⟨1331, 1335, 256, 43, 14, 1, false⟩,
   ⟨1335, 1339, 256, 43, 13, 1, false⟩, ⟨1339, 1343, 256, 43, 13, 1, false⟩,
   ⟨1343, 1347, 256, 43, 13, 1, false⟩, ⟨1347, 1351, 256, 43, 13, 1, false⟩,
   ⟨1351, 1355, 256, 43, 13, 1, false⟩, ⟨1355, 1359, 256, 43, 13, 1, false⟩,
   ⟨1359, 1363, 256, 43, 13, 1, false⟩, ⟨1363, 1367, 256, 43, 13, 1, false⟩,
   ⟨1367, 1371, 256, 43, 12, 1, false⟩, ⟨1371, 1375, 256, 43, 12, 1, false⟩,
   ⟨1375, 1379, 256, 43, 12, 1, false⟩, ⟨1379, 1383, 256, 43, 12, 1, false⟩,
   ⟨1383, 1387, 256, 43, 12, 1, false⟩, ⟨1387, 1391, 256, 43, 12, 1, false⟩,
   ⟨1391, 1395, 256, 43, 12, 1, false⟩, ⟨1395, 1399, 256, 43, 12, 1, false⟩,
   ⟨1399, 1403, 256, 43, 12, 1, false⟩, ⟨1403, 1407, 256, 43, 12, 1, false⟩,
   ⟨1407, 1411, 256, 43, 12, 1, false⟩, ⟨1411, 1415, 256, 43, 12, 1, false⟩,
   ⟨1415, 1419, 256, 43, 12, 1, false⟩, ⟨1419, 1423, 256, 43, 12, 1, false⟩,
   ⟨1423, 1427, 256, 43, 12, 1, false⟩, ⟨1427, 1435, 256, 43, 15, 1, false⟩,
   ⟨1435, 1443, 256, 43, 14, 1, false⟩, ⟨1443, 1451, 256, 43, 14, 1, false⟩,
   ⟨1451, 1459, 256, 43, 13, 1, false⟩, ⟨1459, 1467, 256, 43, 13, 1, false⟩,
   ⟨1467, 1475, 256, 43, 13, 1, false⟩, ⟨1475, 1483, 256, 43, 13, 1, false⟩,
   ⟨1483, 1491, 256, 43, 13, 1, false⟩, ⟨1491, 1499, 256, 43, 13, 1, false⟩,
   ⟨1499, 1507, 256, 43, 13, 1, false⟩, ⟨1507, 1515, 256, 43, 13, 1, false⟩,
   ⟨1515, 1523, 256, 43, 13, 1, false⟩, ⟨1523, 1531, 256, 43, 13, 1, false⟩,
   ⟨1531, 1539, 256, 43, 13, 1, false⟩, ⟨1539, 1547, 256, 42, 13, 1, false⟩,
   ⟨1547, 1555, 256, 42, 13, 1, false⟩, ⟨1555, 1563, 256, 42, 13, 1, false⟩,
   ⟨1563, 1571, 256, 42, 14, 1, false⟩, ⟨1571, 1579, 256, 42, 14, 1, false⟩,
   ⟨1579, 1583, 256, 42, 11, 1, false⟩, ⟨1583, 1587, 256, 42, 11, 1, false⟩,
   ⟨1587, 1591, 256, 42, 11, 1, false⟩, ⟨1591, 1595, 256, 42, 11, 1, false⟩,
   ⟨1595, 1599, 256, 42, 11, 1, false⟩, ⟨1599, 1603, 256, 42, 11, 1, false⟩]
def pcp021_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨1603, 1607, 256, 42, 11, 1, false⟩, ⟨1607, 1611, 256, 42, 11, 1, false⟩,
   ⟨1611, 1615, 256, 42, 11, 1, false⟩, ⟨1615, 1619, 256, 42, 11, 1, false⟩,
   ⟨1619, 1623, 256, 42, 11, 1, false⟩, ⟨1623, 1627, 256, 42, 11, 1, false⟩,
   ⟨1627, 1631, 256, 42, 12, 1, false⟩, ⟨1631, 1635, 256, 42, 12, 1, false⟩,
   ⟨1635, 1639, 256, 42, 12, 1, false⟩, ⟨1639, 1643, 256, 42, 12, 1, false⟩,
   ⟨1643, 1647, 256, 42, 12, 1, false⟩, ⟨1647, 1651, 256, 42, 12, 1, false⟩,
   ⟨1651, 1655, 256, 42, 12, 1, false⟩, ⟨1655, 1659, 256, 42, 12, 1, false⟩,
   ⟨1659, 1663, 256, 42, 12, 1, false⟩, ⟨1663, 1667, 256, 42, 12, 1, false⟩,
   ⟨1667, 1671, 256, 42, 12, 1, false⟩, ⟨1671, 1675, 256, 42, 12, 1, false⟩,
   ⟨1675, 1679, 256, 42, 12, 1, false⟩, ⟨1679, 1683, 256, 42, 12, 1, false⟩,
   ⟨1683, 1687, 256, 42, 12, 1, false⟩, ⟨1687, 1691, 256, 42, 12, 1, false⟩,
   ⟨1691, 1695, 256, 42, 12, 1, false⟩, ⟨1695, 1699, 256, 42, 12, 1, false⟩,
   ⟨1699, 1703, 256, 42, 12, 1, false⟩, ⟨1703, 1707, 256, 42, 12, 1, false⟩,
   ⟨1707, 1711, 256, 42, 12, 1, false⟩, ⟨1711, 1715, 256, 42, 11, 1, false⟩,
   ⟨1715, 1719, 256, 42, 11, 1, false⟩, ⟨1719, 1723, 256, 42, 11, 1, false⟩,
   ⟨1723, 1727, 256, 42, 11, 1, false⟩, ⟨1727, 1731, 256, 42, 11, 1, false⟩,
   ⟨1731, 1735, 256, 42, 11, 1, false⟩, ⟨1735, 1739, 256, 42, 11, 1, false⟩,
   ⟨1739, 1743, 256, 42, 11, 1, false⟩, ⟨1743, 1747, 256, 42, 11, 1, false⟩,
   ⟨1747, 1755, 256, 42, 14, 1, false⟩, ⟨1755, 1763, 256, 42, 13, 1, false⟩,
   ⟨1763, 1771, 256, 42, 12, 1, false⟩, ⟨1771, 1779, 256, 42, 12, 1, false⟩,
   ⟨1779, 1787, 256, 42, 12, 1, false⟩, ⟨1787, 1795, 256, 42, 11, 1, false⟩,
   ⟨1795, 1803, 256, 41, 11, 1, false⟩, ⟨1803, 1811, 256, 41, 11, 1, false⟩,
   ⟨1811, 1819, 256, 41, 11, 1, false⟩, ⟨1819, 1827, 256, 41, 11, 1, false⟩,
   ⟨1827, 1835, 256, 41, 11, 1, false⟩, ⟨1835, 1843, 256, 41, 10, 1, false⟩,
   ⟨1843, 1851, 256, 41, 10, 1, false⟩, ⟨1851, 1859, 256, 41, 10, 1, false⟩,
   ⟨1859, 1867, 256, 41, 10, 1, false⟩, ⟨1867, 1875, 256, 41, 10, 1, false⟩,
   ⟨1875, 1883, 256, 41, 10, 1, false⟩, ⟨1883, 1891, 256, 41, 9, 1, false⟩,
   ⟨1891, 1899, 256, 41, 9, 1, false⟩, ⟨1899, 1915, 256, 41, 13, 1, false⟩,
   ⟨1915, 1931, 256, 41, 11, 1, false⟩, ⟨1931, 1947, 256, 41, 11, 1, false⟩,
   ⟨1947, 1963, 256, 41, 10, 1, false⟩, ⟨1963, 1979, 256, 41, 10, 1, false⟩]
def pcp021_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨1979, 1995, 256, 41, 9, 1, false⟩, ⟨1995, 2011, 256, 41, 9, 1, false⟩,
   ⟨2011, 2027, 256, 41, 9, 1, false⟩, ⟨2027, 2043, 256, 41, 9, 1, false⟩,
   ⟨2043, 2059, 256, 41, 9, 1, false⟩, ⟨2059, 2075, 256, 40, 9, 1, false⟩,
   ⟨2075, 2091, 256, 40, 8, 1, false⟩, ⟨2091, 2107, 256, 40, 8, 1, false⟩,
   ⟨2107, 2123, 256, 40, 8, 1, false⟩, ⟨2123, 2139, 256, 40, 8, 1, false⟩,
   ⟨2139, 2155, 256, 40, 8, 1, false⟩, ⟨2155, 2171, 256, 40, 8, 1, false⟩,
   ⟨2171, 2203, 256, 40, 10, 1, false⟩, ⟨2203, 2235, 256, 40, 9, 1, false⟩,
   ⟨2235, 2267, 256, 40, 9, 1, false⟩, ⟨2267, 2299, 256, 40, 8, 1, false⟩,
   ⟨2299, 2331, 256, 40, 8, 1, false⟩, ⟨2331, 2363, 256, 39, 8, 1, false⟩,
   ⟨2363, 2395, 256, 39, 7, 1, false⟩, ⟨2395, 2427, 256, 39, 7, 1, false⟩,
   ⟨2427, 2459, 256, 39, 7, 1, false⟩, ⟨2459, 2491, 256, 39, 7, 1, false⟩,
   ⟨2491, 2523, 256, 39, 7, 1, false⟩, ⟨2523, 2555, 256, 39, 7, 1, false⟩,
   ⟨2555, 2587, 256, 39, 7, 1, false⟩, ⟨2587, 2619, 256, 38, 6, 1, false⟩,
   ⟨2619, 2651, 256, 38, 6, 1, false⟩, ⟨2651, 2683, 256, 38, 6, 1, false⟩,
   ⟨2683, 2747, 256, 38, 9, 1, false⟩, ⟨2747, 2811, 256, 38, 8, 1, false⟩,
   ⟨2811, 2875, 256, 38, 7, 1, false⟩, ⟨2875, 2939, 256, 37, 7, 1, false⟩,
   ⟨2939, 3003, 256, 37, 7, 1, false⟩, ⟨3003, 3067, 256, 37, 6, 1, false⟩,
   ⟨3067, 3131, 256, 37, 6, 1, false⟩, ⟨3131, 3195, 256, 36, 6, 1, false⟩,
   ⟨3195, 3259, 256, 36, 6, 1, false⟩, ⟨3259, 3323, 256, 36, 5, 1, false⟩,
   ⟨3323, 3387, 256, 36, 5, 1, false⟩, ⟨3387, 3451, 256, 35, 5, 1, false⟩,
   ⟨3451, 3515, 256, 35, 5, 1, false⟩, ⟨3515, 3579, 256, 35, 5, 1, false⟩,
   ⟨3579, 3643, 256, 35, 5, 1, false⟩, ⟨3643, 3707, 256, 34, 5, 1, false⟩,
   ⟨3707, 3835, 256, 34, 8, 1, false⟩, ⟨3835, 3963, 256, 34, 7, 1, false⟩,
   ⟨3963, 4091, 256, 33, 6, 1, false⟩, ⟨4091, 4219, 256, 33, 6, 1, false⟩,
   ⟨4219, 4347, 256, 32, 5, 1, false⟩, ⟨4347, 4475, 256, 32, 5, 1, false⟩,
   ⟨4475, 4603, 256, 31, 5, 1, false⟩, ⟨4603, 4731, 256, 31, 5, 1, false⟩,
   ⟨4731, 4859, 256, 30, 5, 1, false⟩, ⟨4859, 4987, 256, 30, 5, 1, false⟩,
   ⟨4987, 5115, 256, 29, 6, 0, false⟩, ⟨5115, 5243, 256, 29, 5, 0, false⟩,
   ⟨5243, 5371, 256, 28, 5, 0, false⟩, ⟨5371, 5499, 256, 28, 5, 0, false⟩,
   ⟨5499, 5627, 256, 27, 5, 0, false⟩, ⟨5627, 5883, 256, 27, 8, 1, false⟩]
def pcp021_od2_s1_boxes_c3 : List OddFastBox :=
  [⟨5883, 6139, 256, 26, 6, 1, false⟩, ⟨6139, 6395, 256, 25, 6, 1, false⟩,
   ⟨6395, 6651, 256, 24, 6, 0, false⟩, ⟨6651, 6907, 256, 23, 6, 0, false⟩,
   ⟨6907, 7163, 256, 22, 5, 0, false⟩, ⟨7163, 7419, 256, 21, 5, 0, false⟩,
   ⟨7419, 7675, 256, 20, 5, 0, false⟩, ⟨7675, 7931, 256, 19, 5, 0, false⟩,
   ⟨7931, 8187, 256, 18, 5, 0, false⟩, ⟨8187, 8443, 256, 17, 4, 0, false⟩,
   ⟨8443, 8699, 256, 16, 4, 0, false⟩, ⟨8699, 8955, 256, 15, 4, 0, false⟩,
   ⟨8955, 9211, 256, 14, 4, 0, false⟩, ⟨9211, 9467, 256, 13, 4, 0, false⟩,
   ⟨9467, 9979, 256, 12, 9, 0, false⟩, ⟨9979, 10491, 256, 10, 6, 0, false⟩,
   ⟨10491, 11003, 256, 8, 5, 0, false⟩, ⟨11003, 11515, 256, 6, 5, 0, false⟩,
   ⟨23030, 23803, 512, 4, 4, 0, false⟩, ⟨23803, 24576, 512, 2, 2, 0, false⟩]
def pcp021_od2_s1_boxes : List OddFastBox :=
  pcp021_od2_s1_boxes_c0 ++ pcp021_od2_s1_boxes_c1 ++ pcp021_od2_s1_boxes_c2 ++
  pcp021_od2_s1_boxes_c3
private theorem pcp021_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 2 48 1 24576 512
      1603 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 2 48 1 24576 512
      1302 256 (pcp021_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_59 <|
  hr
private theorem pcp021_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 2 48 1 24576 512
      1979 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 2 48 1 24576 512
      1603 256 (pcp021_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_119 <|
  hr
private theorem pcp021_od2_s1_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 2 48 1 24576 512
      5883 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 2 48 1 24576 512
      1979 256 (pcp021_od2_s1_boxes_c2 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_171 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_172 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_173 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_174 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_175 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_176 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_177 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_178 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_179 <|
  hr
private theorem pcp021_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 2 48 1 24576 512
      5883 256 pcp021_od2_s1_boxes_c3 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_180 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_181 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_182 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_183 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_184 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_185 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_186 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_187 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_188 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_189 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_190 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_191 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_192 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_193 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_194 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_195 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_196 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_197 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_198 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od2_s1_199 <|
  checkOddSegFast_nil (by decide)
theorem pcp021_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 2 48 1 24576 512
      1302 256 pcp021_od2_s1_boxes = true :=
  pcp021_od2_s1_ok_s0 <|
  pcp021_od2_s1_ok_s1 <|
  pcp021_od2_s1_ok_s2 <|
  pcp021_od2_s1_ok_last

theorem pcp021_od2_s1 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 2
        1302 256 24576 512) :=
  pcp021_oddSeg 2 1302 256 (by decide) 24576 512 (by decide)
    pcp021_od2_s1_boxes rfl pcp021_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
