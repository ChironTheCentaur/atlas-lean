/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP062Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,324/625]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp062_od6_s0_0 :
    pcp062_odBoxOk 6
      ⟨56, 57, 8, 41, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_1 :
    pcp062_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_2 :
    pcp062_odBoxOk 6
      ⟨58, 59, 8, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_3 :
    pcp062_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_4 :
    pcp062_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_5 :
    pcp062_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_6 :
    pcp062_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_7 :
    pcp062_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_8 :
    pcp062_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_9 :
    pcp062_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_10 :
    pcp062_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_11 :
    pcp062_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_12 :
    pcp062_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_13 :
    pcp062_odBoxOk 6
      ⟨499, 500, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_14 :
    pcp062_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_15 :
    pcp062_odBoxOk 6
      ⟨501, 502, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_16 :
    pcp062_odBoxOk 6
      ⟨1004, 1005, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_17 :
    pcp062_odBoxOk 6
      ⟨1005, 1006, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_18 :
    pcp062_odBoxOk 6
      ⟨1006, 1007, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_19 :
    pcp062_odBoxOk 6
      ⟨4028, 4029, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s0_20 :
    pcp062_odBoxOk 6
      ⟨4029, 4030, 512, 47, 17, 2, false⟩ = true := by
  decide +kernel
def pcp062_od6_s0_boxes : List OddFastBox :=
  [⟨56, 57, 8, 41, 12, 4, true⟩, ⟨57, 58, 8, 41, 11, 1, true⟩, ⟨58, 59, 8, 41, 12, 1, true⟩,
   ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 9, 1, true⟩,
   ⟨120, 121, 16, 41, 11, 1, false⟩, ⟨121, 122, 16, 41, 11, 1, false⟩,
   ⟨244, 245, 32, 41, 9, 1, false⟩, ⟨245, 246, 32, 41, 10, 1, false⟩,
   ⟨246, 247, 32, 41, 10, 1, false⟩, ⟨247, 248, 32, 41, 11, 1, false⟩,
   ⟨248, 249, 32, 41, 11, 1, false⟩, ⟨498, 499, 64, 41, 11, 1, false⟩,
   ⟨499, 500, 64, 41, 11, 1, false⟩, ⟨500, 501, 64, 41, 11, 1, false⟩,
   ⟨501, 502, 64, 41, 13, 1, false⟩, ⟨1004, 1005, 128, 41, 12, 1, false⟩,
   ⟨1005, 1006, 128, 41, 13, 1, false⟩, ⟨1006, 1007, 128, 41, 15, 1, false⟩,
   ⟨4028, 4029, 512, 47, 14, 1, false⟩, ⟨4029, 4030, 512, 47, 17, 2, false⟩]
theorem pcp062_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 6 48 1 4030 512 56 8 pcp062_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od6_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 6
        56 8 4030 512) :=
  pcp062_oddSeg 6 56 8 (by decide) 4030 512 (by decide)
    pcp062_od6_s0_boxes rfl pcp062_od6_s0_ok

theorem pcp062_od6_s1_0 :
    pcp062_odBoxOk 6
      ⟨2023, 2024, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_1 :
    pcp062_odBoxOk 6
      ⟨1012, 1013, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_2 :
    pcp062_odBoxOk 6
      ⟨1013, 1015, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_3 :
    pcp062_odBoxOk 6
      ⟨1015, 1017, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_4 :
    pcp062_odBoxOk 6
      ⟨1017, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_5 :
    pcp062_odBoxOk 6
      ⟨1019, 1023, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_6 :
    pcp062_odBoxOk 6
      ⟨1023, 1027, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_7 :
    pcp062_odBoxOk 6
      ⟨1027, 1031, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_8 :
    pcp062_odBoxOk 6
      ⟨1031, 1035, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_9 :
    pcp062_odBoxOk 6
      ⟨1035, 1039, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_10 :
    pcp062_odBoxOk 6
      ⟨1039, 1047, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_11 :
    pcp062_odBoxOk 6
      ⟨1047, 1055, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_12 :
    pcp062_odBoxOk 6
      ⟨1055, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_13 :
    pcp062_odBoxOk 6
      ⟨1063, 1071, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_14 :
    pcp062_odBoxOk 6
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_15 :
    pcp062_odBoxOk 6
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_16 :
    pcp062_odBoxOk 6
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_17 :
    pcp062_odBoxOk 6
      ⟨1095, 1111, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_18 :
    pcp062_odBoxOk 6
      ⟨1111, 1127, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_19 :
    pcp062_odBoxOk 6
      ⟨1127, 1143, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_20 :
    pcp062_odBoxOk 6
      ⟨1143, 1159, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_21 :
    pcp062_odBoxOk 6
      ⟨1159, 1175, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_22 :
    pcp062_odBoxOk 6
      ⟨1175, 1191, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_23 :
    pcp062_odBoxOk 6
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_24 :
    pcp062_odBoxOk 6
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_25 :
    pcp062_odBoxOk 6
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_26 :
    pcp062_odBoxOk 6
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_27 :
    pcp062_odBoxOk 6
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_28 :
    pcp062_odBoxOk 6
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_29 :
    pcp062_odBoxOk 6
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_30 :
    pcp062_odBoxOk 6
      ⟨1303, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_31 :
    pcp062_odBoxOk 6
      ⟨1319, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_32 :
    pcp062_odBoxOk 6
      ⟨1335, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_33 :
    pcp062_odBoxOk 6
      ⟨1351, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_34 :
    pcp062_odBoxOk 6
      ⟨1367, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_35 :
    pcp062_odBoxOk 6
      ⟨1383, 1399, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_36 :
    pcp062_odBoxOk 6
      ⟨1399, 1415, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_37 :
    pcp062_odBoxOk 6
      ⟨1415, 1431, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_38 :
    pcp062_odBoxOk 6
      ⟨1431, 1447, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_39 :
    pcp062_odBoxOk 6
      ⟨1447, 1455, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_40 :
    pcp062_odBoxOk 6
      ⟨1455, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_41 :
    pcp062_odBoxOk 6
      ⟨1463, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_42 :
    pcp062_odBoxOk 6
      ⟨1471, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_43 :
    pcp062_odBoxOk 6
      ⟨1479, 1487, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_44 :
    pcp062_odBoxOk 6
      ⟨1487, 1495, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_45 :
    pcp062_odBoxOk 6
      ⟨1495, 1503, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_46 :
    pcp062_odBoxOk 6
      ⟨1503, 1511, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_47 :
    pcp062_odBoxOk 6
      ⟨1511, 1519, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_48 :
    pcp062_odBoxOk 6
      ⟨1519, 1527, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_49 :
    pcp062_odBoxOk 6
      ⟨1527, 1535, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_50 :
    pcp062_odBoxOk 6
      ⟨1535, 1539, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_51 :
    pcp062_odBoxOk 6
      ⟨1539, 1543, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_52 :
    pcp062_odBoxOk 6
      ⟨1543, 1547, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_53 :
    pcp062_odBoxOk 6
      ⟨1547, 1551, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_54 :
    pcp062_odBoxOk 6
      ⟨1551, 1555, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_55 :
    pcp062_odBoxOk 6
      ⟨1555, 1559, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_56 :
    pcp062_odBoxOk 6
      ⟨1559, 1563, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_57 :
    pcp062_odBoxOk 6
      ⟨1563, 1567, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_58 :
    pcp062_odBoxOk 6
      ⟨1567, 1571, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_59 :
    pcp062_odBoxOk 6
      ⟨1571, 1575, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_60 :
    pcp062_odBoxOk 6
      ⟨1575, 1579, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_61 :
    pcp062_odBoxOk 6
      ⟨1579, 1587, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_62 :
    pcp062_odBoxOk 6
      ⟨1587, 1595, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_63 :
    pcp062_odBoxOk 6
      ⟨1595, 1603, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_64 :
    pcp062_odBoxOk 6
      ⟨1603, 1611, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_65 :
    pcp062_odBoxOk 6
      ⟨1611, 1619, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_66 :
    pcp062_odBoxOk 6
      ⟨1619, 1627, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_67 :
    pcp062_odBoxOk 6
      ⟨1627, 1635, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_68 :
    pcp062_odBoxOk 6
      ⟨1635, 1643, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_69 :
    pcp062_odBoxOk 6
      ⟨1643, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_70 :
    pcp062_odBoxOk 6
      ⟨1651, 1667, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_71 :
    pcp062_odBoxOk 6
      ⟨1667, 1683, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_72 :
    pcp062_odBoxOk 6
      ⟨1683, 1699, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_73 :
    pcp062_odBoxOk 6
      ⟨1699, 1715, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_74 :
    pcp062_odBoxOk 6
      ⟨1715, 1731, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_75 :
    pcp062_odBoxOk 6
      ⟨1731, 1747, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_76 :
    pcp062_odBoxOk 6
      ⟨1747, 1763, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_77 :
    pcp062_odBoxOk 6
      ⟨1763, 1779, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_78 :
    pcp062_odBoxOk 6
      ⟨1779, 1795, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_79 :
    pcp062_odBoxOk 6
      ⟨1795, 1827, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_80 :
    pcp062_odBoxOk 6
      ⟨1827, 1859, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_81 :
    pcp062_odBoxOk 6
      ⟨1859, 1891, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_82 :
    pcp062_odBoxOk 6
      ⟨1891, 1923, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_83 :
    pcp062_odBoxOk 6
      ⟨1923, 1955, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_84 :
    pcp062_odBoxOk 6
      ⟨1955, 1987, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_85 :
    pcp062_odBoxOk 6
      ⟨1987, 2019, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_86 :
    pcp062_odBoxOk 6
      ⟨2019, 2051, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_87 :
    pcp062_odBoxOk 6
      ⟨2051, 2083, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_88 :
    pcp062_odBoxOk 6
      ⟨2083, 2115, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_89 :
    pcp062_odBoxOk 6
      ⟨2115, 2147, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_90 :
    pcp062_odBoxOk 6
      ⟨2147, 2211, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_91 :
    pcp062_odBoxOk 6
      ⟨2211, 2275, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_92 :
    pcp062_odBoxOk 6
      ⟨2275, 2339, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_93 :
    pcp062_odBoxOk 6
      ⟨2339, 2403, 128, 30, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_94 :
    pcp062_odBoxOk 6
      ⟨2403, 2467, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_95 :
    pcp062_odBoxOk 6
      ⟨2467, 2531, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_96 :
    pcp062_odBoxOk 6
      ⟨2531, 2595, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_97 :
    pcp062_odBoxOk 6
      ⟨2595, 2659, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_98 :
    pcp062_odBoxOk 6
      ⟨2659, 2723, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_99 :
    pcp062_odBoxOk 6
      ⟨2723, 2787, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_100 :
    pcp062_odBoxOk 6
      ⟨2787, 2851, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_101 :
    pcp062_odBoxOk 6
      ⟨2851, 2915, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_102 :
    pcp062_odBoxOk 6
      ⟨2915, 2979, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_103 :
    pcp062_odBoxOk 6
      ⟨2979, 3107, 128, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_104 :
    pcp062_odBoxOk 6
      ⟨3107, 3235, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_105 :
    pcp062_odBoxOk 6
      ⟨3235, 3363, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_106 :
    pcp062_odBoxOk 6
      ⟨3363, 3491, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_107 :
    pcp062_odBoxOk 6
      ⟨3491, 3619, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_108 :
    pcp062_odBoxOk 6
      ⟨3619, 3747, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_109 :
    pcp062_odBoxOk 6
      ⟨3747, 3875, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_110 :
    pcp062_odBoxOk 6
      ⟨3875, 4003, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_111 :
    pcp062_odBoxOk 6
      ⟨4003, 4131, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_112 :
    pcp062_odBoxOk 6
      ⟨4131, 4259, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_113 :
    pcp062_odBoxOk 6
      ⟨4259, 4387, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_114 :
    pcp062_odBoxOk 6
      ⟨4387, 4515, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_115 :
    pcp062_odBoxOk 6
      ⟨4515, 4643, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_116 :
    pcp062_odBoxOk 6
      ⟨4643, 4771, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_117 :
    pcp062_odBoxOk 6
      ⟨4771, 5027, 128, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_118 :
    pcp062_odBoxOk 6
      ⟨5027, 5283, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_119 :
    pcp062_odBoxOk 6
      ⟨5283, 5539, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_120 :
    pcp062_odBoxOk 6
      ⟨5539, 5795, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_121 :
    pcp062_odBoxOk 6
      ⟨11590, 11939, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od6_s1_122 :
    pcp062_odBoxOk 6
      ⟨11939, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp062_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨2023, 2024, 256, 47, 13, 1, false⟩, ⟨1012, 1013, 128, 41, 13, 1, false⟩,
   ⟨1013, 1015, 128, 41, 15, 1, false⟩, ⟨1015, 1017, 128, 41, 12, 1, false⟩,
   ⟨1017, 1019, 128, 41, 11, 1, false⟩, ⟨1019, 1023, 128, 41, 13, 1, false⟩,
   ⟨1023, 1027, 128, 41, 11, 1, false⟩, ⟨1027, 1031, 128, 40, 10, 1, false⟩,
   ⟨1031, 1035, 128, 40, 10, 1, false⟩, ⟨1035, 1039, 128, 40, 9, 1, false⟩,
   ⟨1039, 1047, 128, 40, 11, 1, false⟩, ⟨1047, 1055, 128, 40, 10, 1, false⟩,
   ⟨1055, 1063, 128, 40, 9, 1, false⟩, ⟨1063, 1071, 128, 40, 9, 1, false⟩,
   ⟨1071, 1079, 128, 40, 8, 1, false⟩, ⟨1079, 1087, 128, 40, 8, 1, false⟩,
   ⟨1087, 1095, 128, 40, 8, 1, false⟩, ⟨1095, 1111, 128, 40, 11, 1, false⟩,
   ⟨1111, 1127, 128, 40, 9, 1, false⟩, ⟨1127, 1143, 128, 40, 8, 1, false⟩,
   ⟨1143, 1159, 128, 40, 8, 1, false⟩, ⟨1159, 1175, 128, 39, 8, 1, false⟩,
   ⟨1175, 1191, 128, 39, 8, 1, false⟩, ⟨1191, 1207, 128, 39, 7, 1, false⟩,
   ⟨1207, 1223, 128, 39, 7, 1, false⟩, ⟨1223, 1239, 128, 39, 7, 1, false⟩,
   ⟨1239, 1255, 128, 39, 7, 1, false⟩, ⟨1255, 1271, 128, 39, 7, 1, false⟩,
   ⟨1271, 1287, 128, 39, 7, 1, false⟩, ⟨1287, 1303, 128, 38, 7, 1, false⟩,
   ⟨1303, 1319, 128, 38, 7, 1, false⟩, ⟨1319, 1335, 128, 38, 7, 1, false⟩,
   ⟨1335, 1351, 128, 38, 7, 1, false⟩, ⟨1351, 1367, 128, 38, 7, 1, false⟩,
   ⟨1367, 1383, 128, 38, 7, 1, false⟩, ⟨1383, 1399, 128, 38, 8, 1, false⟩,
   ⟨1399, 1415, 128, 38, 8, 1, false⟩, ⟨1415, 1431, 128, 37, 8, 1, false⟩,
   ⟨1431, 1447, 128, 37, 9, 1, false⟩, ⟨1447, 1455, 128, 37, 7, 1, false⟩,
   ⟨1455, 1463, 128, 37, 7, 1, false⟩, ⟨1463, 1471, 128, 37, 7, 1, false⟩,
   ⟨1471, 1479, 128, 37, 7, 1, false⟩, ⟨1479, 1487, 128, 37, 7, 1, false⟩,
   ⟨1487, 1495, 128, 37, 8, 1, false⟩, ⟨1495, 1503, 128, 37, 8, 1, false⟩,
   ⟨1503, 1511, 128, 37, 8, 1, false⟩, ⟨1511, 1519, 128, 37, 9, 1, false⟩,
   ⟨1519, 1527, 128, 37, 9, 1, false⟩, ⟨1527, 1535, 128, 37, 10, 1, false⟩,
   ⟨1535, 1539, 128, 37, 8, 1, false⟩, ⟨1539, 1543, 128, 36, 8, 1, false⟩,
   ⟨1543, 1547, 128, 36, 9, 1, false⟩, ⟨1547, 1551, 128, 36, 9, 1, false⟩,
   ⟨1551, 1555, 128, 36, 9, 1, false⟩, ⟨1555, 1559, 128, 36, 9, 1, false⟩,
   ⟨1559, 1563, 128, 36, 9, 1, false⟩, ⟨1563, 1567, 128, 36, 9, 1, false⟩,
   ⟨1567, 1571, 128, 36, 9, 1, false⟩, ⟨1571, 1575, 128, 36, 8, 1, false⟩]
def pcp062_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨1575, 1579, 128, 36, 8, 1, false⟩, ⟨1579, 1587, 128, 36, 11, 1, false⟩,
   ⟨1587, 1595, 128, 36, 9, 1, false⟩, ⟨1595, 1603, 128, 36, 9, 1, false⟩,
   ⟨1603, 1611, 128, 36, 8, 1, false⟩, ⟨1611, 1619, 128, 36, 8, 1, false⟩,
   ⟨1619, 1627, 128, 36, 7, 1, false⟩, ⟨1627, 1635, 128, 36, 7, 1, false⟩,
   ⟨1635, 1643, 128, 36, 7, 1, false⟩, ⟨1643, 1651, 128, 36, 7, 1, false⟩,
   ⟨1651, 1667, 128, 36, 9, 1, false⟩, ⟨1667, 1683, 128, 35, 8, 1, false⟩,
   ⟨1683, 1699, 128, 35, 7, 1, false⟩, ⟨1699, 1715, 128, 35, 7, 1, false⟩,
   ⟨1715, 1731, 128, 35, 7, 1, false⟩, ⟨1731, 1747, 128, 35, 6, 1, false⟩,
   ⟨1747, 1763, 128, 35, 6, 1, false⟩, ⟨1763, 1779, 128, 35, 6, 1, false⟩,
   ⟨1779, 1795, 128, 35, 6, 1, false⟩, ⟨1795, 1827, 128, 34, 8, 1, false⟩,
   ⟨1827, 1859, 128, 34, 7, 1, false⟩, ⟨1859, 1891, 128, 34, 7, 1, false⟩,
   ⟨1891, 1923, 128, 34, 6, 1, false⟩, ⟨1923, 1955, 128, 33, 6, 1, false⟩,
   ⟨1955, 1987, 128, 33, 5, 1, false⟩, ⟨1987, 2019, 128, 33, 5, 1, false⟩,
   ⟨2019, 2051, 128, 33, 5, 1, false⟩, ⟨2051, 2083, 128, 32, 5, 1, false⟩,
   ⟨2083, 2115, 128, 32, 5, 1, false⟩, ⟨2115, 2147, 128, 32, 5, 1, false⟩,
   ⟨2147, 2211, 128, 32, 7, 1, false⟩, ⟨2211, 2275, 128, 31, 6, 1, false⟩,
   ⟨2275, 2339, 128, 31, 6, 1, false⟩, ⟨2339, 2403, 128, 30, 10, 0, false⟩,
   ⟨2403, 2467, 128, 30, 6, 0, false⟩, ⟨2467, 2531, 128, 29, 5, 0, false⟩,
   ⟨2531, 2595, 128, 29, 5, 0, false⟩, ⟨2595, 2659, 128, 28, 5, 0, false⟩,
   ⟨2659, 2723, 128, 28, 5, 0, false⟩, ⟨2723, 2787, 128, 27, 5, 0, false⟩,
   ⟨2787, 2851, 128, 27, 5, 0, false⟩, ⟨2851, 2915, 128, 26, 4, 0, false⟩,
   ⟨2915, 2979, 128, 26, 4, 0, false⟩, ⟨2979, 3107, 128, 25, 7, 1, false⟩,
   ⟨3107, 3235, 128, 24, 6, 0, false⟩, ⟨3235, 3363, 128, 23, 5, 0, false⟩,
   ⟨3363, 3491, 128, 22, 5, 0, false⟩, ⟨3491, 3619, 128, 21, 5, 0, false⟩,
   ⟨3619, 3747, 128, 20, 5, 0, false⟩, ⟨3747, 3875, 128, 19, 5, 0, false⟩,
   ⟨3875, 4003, 128, 18, 5, 0, false⟩, ⟨4003, 4131, 128, 17, 5, 0, false⟩,
   ⟨4131, 4259, 128, 16, 4, 0, false⟩, ⟨4259, 4387, 128, 15, 4, 0, false⟩,
   ⟨4387, 4515, 128, 14, 4, 0, false⟩, ⟨4515, 4643, 128, 13, 4, 0, false⟩,
   ⟨4643, 4771, 128, 12, 4, 0, false⟩, ⟨4771, 5027, 128, 11, 7, 1, false⟩,
   ⟨5027, 5283, 128, 9, 6, 0, false⟩, ⟨5283, 5539, 128, 7, 5, 0, false⟩]
def pcp062_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨5539, 5795, 128, 5, 5, 0, false⟩, ⟨11590, 11939, 256, 3, 3, 0, false⟩,
   ⟨11939, 12288, 256, 2, 2, 0, false⟩]
def pcp062_od6_s1_boxes : List OddFastBox :=
  pcp062_od6_s1_boxes_c0 ++ pcp062_od6_s1_boxes_c1 ++ pcp062_od6_s1_boxes_c2
private theorem pcp062_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 6 48 1 12288 256
      1575 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 6 48 1 12288 256
      2023 256 (pcp062_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_59 <|
  hr
private theorem pcp062_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 6 48 1 12288 256
      5539 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 6 48 1 12288 256
      1575 128 (pcp062_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_119 <|
  hr
private theorem pcp062_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 6 48 1 12288 256
      5539 128 pcp062_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od6_s1_122 <|
  checkOddSegFast_nil (by decide)
theorem pcp062_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 6 48 1 12288 256
      2023 256 pcp062_od6_s1_boxes = true :=
  pcp062_od6_s1_ok_s0 <|
  pcp062_od6_s1_ok_s1 <|
  pcp062_od6_s1_ok_last

theorem pcp062_od6_s1 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 6
        2023 256 12288 256) :=
  pcp062_oddSeg 6 2023 256 (by decide) 12288 256 (by decide)
    pcp062_od6_s1_boxes rfl pcp062_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
