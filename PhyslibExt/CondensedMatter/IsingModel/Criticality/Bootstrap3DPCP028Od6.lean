/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP028Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[541/400,34/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp028_od6_s0_0 :
    pcp028_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_1 :
    pcp028_odBoxOk 6
      ⟨113, 114, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_2 :
    pcp028_odBoxOk 6
      ⟨228, 229, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_3 :
    pcp028_odBoxOk 6
      ⟨229, 230, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_4 :
    pcp028_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_5 :
    pcp028_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_6 :
    pcp028_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_7 :
    pcp028_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_8 :
    pcp028_odBoxOk 6
      ⟨234, 235, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_9 :
    pcp028_odBoxOk 6
      ⟨470, 471, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_10 :
    pcp028_odBoxOk 6
      ⟨471, 472, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_11 :
    pcp028_odBoxOk 6
      ⟨472, 473, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_12 :
    pcp028_odBoxOk 6
      ⟨473, 474, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_13 :
    pcp028_odBoxOk 6
      ⟨948, 949, 128, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_14 :
    pcp028_odBoxOk 6
      ⟨1898, 1899, 256, 47, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od6_s0_15 :
    pcp028_odBoxOk 6
      ⟨1899, 1900, 256, 47, 15, 4, true⟩ = true := by
  decide +kernel
def pcp028_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 12, 1, true⟩, ⟨113, 114, 16, 41, 13, 1, true⟩,
   ⟨228, 229, 32, 41, 10, 1, true⟩, ⟨229, 230, 32, 41, 10, 1, true⟩,
   ⟨230, 231, 32, 41, 10, 1, true⟩, ⟨231, 232, 32, 41, 10, 1, true⟩,
   ⟨232, 233, 32, 41, 11, 1, true⟩, ⟨233, 234, 32, 41, 11, 1, true⟩,
   ⟨234, 235, 32, 41, 12, 1, true⟩, ⟨470, 471, 64, 41, 11, 1, true⟩,
   ⟨471, 472, 64, 41, 11, 1, true⟩, ⟨472, 473, 64, 41, 12, 1, true⟩,
   ⟨473, 474, 64, 41, 13, 1, true⟩, ⟨948, 949, 128, 41, 13, 1, true⟩,
   ⟨1898, 1899, 256, 47, 13, 1, true⟩, ⟨1899, 1900, 256, 47, 15, 4, true⟩]
theorem pcp028_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 6 48 1 1900 256 112 16 pcp028_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp028_od6_s0 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 6
        112 16 1900 256) :=
  pcp028_oddSeg 6 112 16 (by decide) 1900 256 (by decide)
    pcp028_od6_s0_boxes rfl pcp028_od6_s0_ok

theorem pcp028_od6_s1_0 :
    pcp028_odBoxOk 6
      ⟨994, 995, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_1 :
    pcp028_odBoxOk 6
      ⟨995, 997, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_2 :
    pcp028_odBoxOk 6
      ⟨997, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_3 :
    pcp028_odBoxOk 6
      ⟨999, 1001, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_4 :
    pcp028_odBoxOk 6
      ⟨1001, 1003, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_5 :
    pcp028_odBoxOk 6
      ⟨1003, 1007, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_6 :
    pcp028_odBoxOk 6
      ⟨1007, 1011, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_7 :
    pcp028_odBoxOk 6
      ⟨1011, 1015, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_8 :
    pcp028_odBoxOk 6
      ⟨1015, 1019, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_9 :
    pcp028_odBoxOk 6
      ⟨1019, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_10 :
    pcp028_odBoxOk 6
      ⟨1023, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_11 :
    pcp028_odBoxOk 6
      ⟨1027, 1031, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_12 :
    pcp028_odBoxOk 6
      ⟨1031, 1035, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_13 :
    pcp028_odBoxOk 6
      ⟨1035, 1039, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_14 :
    pcp028_odBoxOk 6
      ⟨1039, 1047, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_15 :
    pcp028_odBoxOk 6
      ⟨1047, 1055, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_16 :
    pcp028_odBoxOk 6
      ⟨1055, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_17 :
    pcp028_odBoxOk 6
      ⟨1063, 1071, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_18 :
    pcp028_odBoxOk 6
      ⟨1071, 1079, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_19 :
    pcp028_odBoxOk 6
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_20 :
    pcp028_odBoxOk 6
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_21 :
    pcp028_odBoxOk 6
      ⟨1095, 1103, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_22 :
    pcp028_odBoxOk 6
      ⟨1103, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_23 :
    pcp028_odBoxOk 6
      ⟨1111, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_24 :
    pcp028_odBoxOk 6
      ⟨1119, 1127, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_25 :
    pcp028_odBoxOk 6
      ⟨1127, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_26 :
    pcp028_odBoxOk 6
      ⟨1135, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_27 :
    pcp028_odBoxOk 6
      ⟨1143, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_28 :
    pcp028_odBoxOk 6
      ⟨1151, 1159, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_29 :
    pcp028_odBoxOk 6
      ⟨1159, 1167, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_30 :
    pcp028_odBoxOk 6
      ⟨1167, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_31 :
    pcp028_odBoxOk 6
      ⟨1175, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_32 :
    pcp028_odBoxOk 6
      ⟨1183, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_33 :
    pcp028_odBoxOk 6
      ⟨1191, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_34 :
    pcp028_odBoxOk 6
      ⟨1199, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_35 :
    pcp028_odBoxOk 6
      ⟨1207, 1223, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_36 :
    pcp028_odBoxOk 6
      ⟨1223, 1239, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_37 :
    pcp028_odBoxOk 6
      ⟨1239, 1255, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_38 :
    pcp028_odBoxOk 6
      ⟨1255, 1271, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_39 :
    pcp028_odBoxOk 6
      ⟨1271, 1287, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_40 :
    pcp028_odBoxOk 6
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_41 :
    pcp028_odBoxOk 6
      ⟨1303, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_42 :
    pcp028_odBoxOk 6
      ⟨1319, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_43 :
    pcp028_odBoxOk 6
      ⟨1335, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_44 :
    pcp028_odBoxOk 6
      ⟨1351, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_45 :
    pcp028_odBoxOk 6
      ⟨1367, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_46 :
    pcp028_odBoxOk 6
      ⟨1383, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_47 :
    pcp028_odBoxOk 6
      ⟨1399, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_48 :
    pcp028_odBoxOk 6
      ⟨1415, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_49 :
    pcp028_odBoxOk 6
      ⟨1431, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_50 :
    pcp028_odBoxOk 6
      ⟨1447, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_51 :
    pcp028_odBoxOk 6
      ⟨1463, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_52 :
    pcp028_odBoxOk 6
      ⟨1479, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_53 :
    pcp028_odBoxOk 6
      ⟨1495, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_54 :
    pcp028_odBoxOk 6
      ⟨1511, 1527, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_55 :
    pcp028_odBoxOk 6
      ⟨1527, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_56 :
    pcp028_odBoxOk 6
      ⟨1543, 1559, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_57 :
    pcp028_odBoxOk 6
      ⟨1559, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_58 :
    pcp028_odBoxOk 6
      ⟨1575, 1591, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_59 :
    pcp028_odBoxOk 6
      ⟨1591, 1607, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_60 :
    pcp028_odBoxOk 6
      ⟨1607, 1623, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_61 :
    pcp028_odBoxOk 6
      ⟨1623, 1639, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_62 :
    pcp028_odBoxOk 6
      ⟨1639, 1655, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_63 :
    pcp028_odBoxOk 6
      ⟨1655, 1671, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_64 :
    pcp028_odBoxOk 6
      ⟨1671, 1687, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_65 :
    pcp028_odBoxOk 6
      ⟨1687, 1703, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_66 :
    pcp028_odBoxOk 6
      ⟨1703, 1719, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_67 :
    pcp028_odBoxOk 6
      ⟨1719, 1735, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_68 :
    pcp028_odBoxOk 6
      ⟨1735, 1751, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_69 :
    pcp028_odBoxOk 6
      ⟨1751, 1767, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_70 :
    pcp028_odBoxOk 6
      ⟨1767, 1799, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_71 :
    pcp028_odBoxOk 6
      ⟨1799, 1831, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_72 :
    pcp028_odBoxOk 6
      ⟨1831, 1863, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_73 :
    pcp028_odBoxOk 6
      ⟨1863, 1895, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_74 :
    pcp028_odBoxOk 6
      ⟨1895, 1927, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_75 :
    pcp028_odBoxOk 6
      ⟨1927, 1959, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_76 :
    pcp028_odBoxOk 6
      ⟨1959, 1991, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_77 :
    pcp028_odBoxOk 6
      ⟨1991, 2023, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_78 :
    pcp028_odBoxOk 6
      ⟨2023, 2055, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_79 :
    pcp028_odBoxOk 6
      ⟨2055, 2087, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_80 :
    pcp028_odBoxOk 6
      ⟨2087, 2119, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_81 :
    pcp028_odBoxOk 6
      ⟨2119, 2151, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_82 :
    pcp028_odBoxOk 6
      ⟨2151, 2183, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_83 :
    pcp028_odBoxOk 6
      ⟨2183, 2215, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_84 :
    pcp028_odBoxOk 6
      ⟨2215, 2247, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_85 :
    pcp028_odBoxOk 6
      ⟨2247, 2279, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_86 :
    pcp028_odBoxOk 6
      ⟨2279, 2311, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_87 :
    pcp028_odBoxOk 6
      ⟨2311, 2375, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_88 :
    pcp028_odBoxOk 6
      ⟨2375, 2439, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_89 :
    pcp028_odBoxOk 6
      ⟨2439, 2503, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_90 :
    pcp028_odBoxOk 6
      ⟨2503, 2567, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_91 :
    pcp028_odBoxOk 6
      ⟨2567, 2631, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_92 :
    pcp028_odBoxOk 6
      ⟨2631, 2695, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_93 :
    pcp028_odBoxOk 6
      ⟨2695, 2759, 128, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_94 :
    pcp028_odBoxOk 6
      ⟨2759, 2823, 128, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_95 :
    pcp028_odBoxOk 6
      ⟨2823, 2887, 128, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_96 :
    pcp028_odBoxOk 6
      ⟨2887, 2951, 128, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_97 :
    pcp028_odBoxOk 6
      ⟨2951, 3015, 128, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_98 :
    pcp028_odBoxOk 6
      ⟨3015, 3079, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_99 :
    pcp028_odBoxOk 6
      ⟨3079, 3143, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_100 :
    pcp028_odBoxOk 6
      ⟨3143, 3207, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_101 :
    pcp028_odBoxOk 6
      ⟨3207, 3271, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_102 :
    pcp028_odBoxOk 6
      ⟨3271, 3399, 128, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_103 :
    pcp028_odBoxOk 6
      ⟨3399, 3527, 128, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_104 :
    pcp028_odBoxOk 6
      ⟨3527, 3655, 128, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_105 :
    pcp028_odBoxOk 6
      ⟨3655, 3783, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_106 :
    pcp028_odBoxOk 6
      ⟨3783, 3911, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_107 :
    pcp028_odBoxOk 6
      ⟨3911, 4039, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_108 :
    pcp028_odBoxOk 6
      ⟨4039, 4167, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_109 :
    pcp028_odBoxOk 6
      ⟨4167, 4295, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_110 :
    pcp028_odBoxOk 6
      ⟨4295, 4423, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_111 :
    pcp028_odBoxOk 6
      ⟨4423, 4551, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_112 :
    pcp028_odBoxOk 6
      ⟨4551, 4679, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_113 :
    pcp028_odBoxOk 6
      ⟨4679, 4807, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_114 :
    pcp028_odBoxOk 6
      ⟨4807, 4935, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_115 :
    pcp028_odBoxOk 6
      ⟨4935, 5063, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_116 :
    pcp028_odBoxOk 6
      ⟨5063, 5319, 128, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_117 :
    pcp028_odBoxOk 6
      ⟨5319, 5575, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_118 :
    pcp028_odBoxOk 6
      ⟨5575, 5831, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_119 :
    pcp028_odBoxOk 6
      ⟨11662, 11975, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od6_s1_120 :
    pcp028_odBoxOk 6
      ⟨11975, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp028_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨994, 995, 128, 41, 13, 1, false⟩, ⟨995, 997, 128, 41, 13, 1, false⟩,
   ⟨997, 999, 128, 41, 11, 1, false⟩, ⟨999, 1001, 128, 41, 11, 1, false⟩,
   ⟨1001, 1003, 128, 41, 11, 1, false⟩, ⟨1003, 1007, 128, 41, 12, 1, false⟩,
   ⟨1007, 1011, 128, 41, 11, 1, false⟩, ⟨1011, 1015, 128, 41, 10, 1, false⟩,
   ⟨1015, 1019, 128, 41, 10, 1, false⟩, ⟨1019, 1023, 128, 41, 9, 1, false⟩,
   ⟨1023, 1027, 128, 41, 9, 1, false⟩, ⟨1027, 1031, 128, 40, 9, 1, false⟩,
   ⟨1031, 1035, 128, 40, 9, 1, false⟩, ⟨1035, 1039, 128, 40, 9, 1, false⟩,
   ⟨1039, 1047, 128, 40, 12, 1, false⟩, ⟨1047, 1055, 128, 40, 10, 1, false⟩,
   ⟨1055, 1063, 128, 40, 9, 1, false⟩, ⟨1063, 1071, 128, 40, 9, 1, false⟩,
   ⟨1071, 1079, 128, 40, 9, 1, false⟩, ⟨1079, 1087, 128, 40, 8, 1, false⟩,
   ⟨1087, 1095, 128, 40, 8, 1, false⟩, ⟨1095, 1103, 128, 40, 8, 1, false⟩,
   ⟨1103, 1111, 128, 40, 7, 1, false⟩, ⟨1111, 1119, 128, 40, 7, 1, false⟩,
   ⟨1119, 1127, 128, 40, 7, 1, false⟩, ⟨1127, 1135, 128, 40, 7, 1, false⟩,
   ⟨1135, 1143, 128, 40, 7, 1, false⟩, ⟨1143, 1151, 128, 40, 7, 1, false⟩,
   ⟨1151, 1159, 128, 40, 7, 1, false⟩, ⟨1159, 1167, 128, 39, 7, 1, false⟩,
   ⟨1167, 1175, 128, 39, 7, 1, false⟩, ⟨1175, 1183, 128, 39, 7, 1, false⟩,
   ⟨1183, 1191, 128, 39, 7, 1, false⟩, ⟨1191, 1199, 128, 39, 7, 1, false⟩,
   ⟨1199, 1207, 128, 39, 7, 1, false⟩, ⟨1207, 1223, 128, 39, 9, 1, false⟩,
   ⟨1223, 1239, 128, 39, 9, 1, false⟩, ⟨1239, 1255, 128, 39, 9, 1, false⟩,
   ⟨1255, 1271, 128, 39, 8, 1, false⟩, ⟨1271, 1287, 128, 39, 8, 1, false⟩,
   ⟨1287, 1303, 128, 38, 7, 1, false⟩, ⟨1303, 1319, 128, 38, 7, 1, false⟩,
   ⟨1319, 1335, 128, 38, 7, 1, false⟩, ⟨1335, 1351, 128, 38, 7, 1, false⟩,
   ⟨1351, 1367, 128, 38, 7, 1, false⟩, ⟨1367, 1383, 128, 38, 7, 1, false⟩,
   ⟨1383, 1399, 128, 38, 7, 1, false⟩, ⟨1399, 1415, 128, 38, 7, 1, false⟩,
   ⟨1415, 1431, 128, 37, 7, 1, false⟩, ⟨1431, 1447, 128, 37, 7, 1, false⟩,
   ⟨1447, 1463, 128, 37, 7, 1, false⟩, ⟨1463, 1479, 128, 37, 7, 1, false⟩,
   ⟨1479, 1495, 128, 37, 7, 1, false⟩, ⟨1495, 1511, 128, 37, 7, 1, false⟩,
   ⟨1511, 1527, 128, 37, 7, 1, false⟩, ⟨1527, 1543, 128, 37, 7, 1, false⟩,
   ⟨1543, 1559, 128, 36, 7, 1, false⟩, ⟨1559, 1575, 128, 36, 6, 1, false⟩,
   ⟨1575, 1591, 128, 36, 6, 1, false⟩, ⟨1591, 1607, 128, 36, 6, 1, false⟩]
def pcp028_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨1607, 1623, 128, 36, 6, 1, false⟩, ⟨1623, 1639, 128, 36, 6, 1, false⟩,
   ⟨1639, 1655, 128, 36, 5, 1, false⟩, ⟨1655, 1671, 128, 36, 5, 1, false⟩,
   ⟨1671, 1687, 128, 35, 5, 1, false⟩, ⟨1687, 1703, 128, 35, 5, 1, false⟩,
   ⟨1703, 1719, 128, 35, 5, 1, false⟩, ⟨1719, 1735, 128, 35, 5, 1, false⟩,
   ⟨1735, 1751, 128, 35, 5, 1, false⟩, ⟨1751, 1767, 128, 35, 5, 1, false⟩,
   ⟨1767, 1799, 128, 35, 8, 1, false⟩, ⟨1799, 1831, 128, 34, 7, 1, false⟩,
   ⟨1831, 1863, 128, 34, 7, 1, false⟩, ⟨1863, 1895, 128, 34, 6, 1, false⟩,
   ⟨1895, 1927, 128, 34, 6, 1, false⟩, ⟨1927, 1959, 128, 33, 5, 1, false⟩,
   ⟨1959, 1991, 128, 33, 5, 1, false⟩, ⟨1991, 2023, 128, 33, 5, 1, false⟩,
   ⟨2023, 2055, 128, 33, 5, 1, false⟩, ⟨2055, 2087, 128, 32, 5, 1, false⟩,
   ⟨2087, 2119, 128, 32, 5, 1, false⟩, ⟨2119, 2151, 128, 32, 5, 1, false⟩,
   ⟨2151, 2183, 128, 32, 5, 1, false⟩, ⟨2183, 2215, 128, 31, 5, 1, false⟩,
   ⟨2215, 2247, 128, 31, 5, 1, false⟩, ⟨2247, 2279, 128, 31, 5, 1, false⟩,
   ⟨2279, 2311, 128, 31, 5, 1, false⟩, ⟨2311, 2375, 128, 30, 7, 1, false⟩,
   ⟨2375, 2439, 128, 30, 6, 1, false⟩, ⟨2439, 2503, 128, 29, 5, 1, false⟩,
   ⟨2503, 2567, 128, 29, 5, 1, false⟩, ⟨2567, 2631, 128, 28, 5, 1, false⟩,
   ⟨2631, 2695, 128, 28, 5, 1, false⟩, ⟨2695, 2759, 128, 27, 5, 1, false⟩,
   ⟨2759, 2823, 128, 27, 5, 1, false⟩, ⟨2823, 2887, 128, 26, 5, 1, false⟩,
   ⟨2887, 2951, 128, 26, 5, 1, false⟩, ⟨2951, 3015, 128, 25, 5, 1, false⟩,
   ⟨3015, 3079, 128, 25, 6, 0, false⟩, ⟨3079, 3143, 128, 24, 5, 0, false⟩,
   ⟨3143, 3207, 128, 24, 5, 0, false⟩, ⟨3207, 3271, 128, 23, 5, 0, false⟩,
   ⟨3271, 3399, 128, 23, 6, 1, false⟩, ⟨3399, 3527, 128, 22, 5, 1, false⟩,
   ⟨3527, 3655, 128, 21, 5, 1, false⟩, ⟨3655, 3783, 128, 20, 6, 0, false⟩,
   ⟨3783, 3911, 128, 19, 5, 0, false⟩, ⟨3911, 4039, 128, 18, 5, 0, false⟩,
   ⟨4039, 4167, 128, 17, 5, 0, false⟩, ⟨4167, 4295, 128, 16, 5, 0, false⟩,
   ⟨4295, 4423, 128, 15, 5, 0, false⟩, ⟨4423, 4551, 128, 14, 4, 0, false⟩,
   ⟨4551, 4679, 128, 13, 4, 0, false⟩, ⟨4679, 4807, 128, 12, 4, 0, false⟩,
   ⟨4807, 4935, 128, 11, 4, 0, false⟩, ⟨4935, 5063, 128, 10, 4, 0, false⟩,
   ⟨5063, 5319, 128, 9, 7, 1, false⟩, ⟨5319, 5575, 128, 7, 6, 0, false⟩,
   ⟨5575, 5831, 128, 5, 5, 0, false⟩, ⟨11662, 11975, 256, 3, 3, 0, false⟩]
def pcp028_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨11975, 12288, 256, 2, 2, 0, false⟩]
def pcp028_od6_s1_boxes : List OddFastBox :=
  pcp028_od6_s1_boxes_c0 ++ pcp028_od6_s1_boxes_c1 ++ pcp028_od6_s1_boxes_c2
private theorem pcp028_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 6 48 1 12288 256
      1607 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 6 48 1 12288 256
      994 128 (pcp028_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_59 <|
  hr
private theorem pcp028_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 6 48 1 12288 256
      11975 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 6 48 1 12288 256
      1607 128 (pcp028_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_119 <|
  hr
private theorem pcp028_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 6 48 1 12288 256
      11975 256 pcp028_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od6_s1_120 <|
  checkOddSegFast_nil (by decide)
theorem pcp028_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 6 48 1 12288 256
      994 128 pcp028_od6_s1_boxes = true :=
  pcp028_od6_s1_ok_s0 <|
  pcp028_od6_s1_ok_s1 <|
  pcp028_od6_s1_ok_last

theorem pcp028_od6_s1 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 6
        994 128 12288 256) :=
  pcp028_oddSeg 6 994 128 (by decide) 12288 256 (by decide)
    pcp028_od6_s1_boxes rfl pcp028_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
