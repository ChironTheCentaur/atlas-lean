/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP063Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[6/5,121/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp063_od3_s0_0 :
    pcp063_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od3_s0_1 :
    pcp063_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp063_od3_s0_2 :
    pcp063_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od3_s0_3 :
    pcp063_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od3_s0_4 :
    pcp063_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp063_od3_s0_5 :
    pcp063_odBoxOk 3
      ⟨270, 271, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp063_od3_s0_6 :
    pcp063_odBoxOk 3
      ⟨1084, 1085, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp063_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 14, 1, true⟩, ⟨65, 66, 16, 44, 13, 4, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 14, 1, true⟩, ⟨134, 135, 32, 44, 14, 4, true⟩,
   ⟨270, 271, 64, 44, 15, 4, true⟩, ⟨1084, 1085, 256, 50, 16, 5, true⟩]
theorem pcp063_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 3 48 1 1085 256 64 16 pcp063_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp063_od3_s0 :
    OnRect 1027 1030 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp063_alpha 48 1 3
        64 16 1085 256) :=
  pcp063_oddSeg 3 64 16 (by decide) 1085 256 (by decide)
    pcp063_od3_s0_boxes rfl pcp063_od3_s0_ok

theorem pcp063_od3_s1_0 :
    pcp063_odBoxOk 3
      ⟨1285, 1287, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_1 :
    pcp063_odBoxOk 3
      ⟨1287, 1291, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_2 :
    pcp063_odBoxOk 3
      ⟨1291, 1295, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_3 :
    pcp063_odBoxOk 3
      ⟨1295, 1303, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_4 :
    pcp063_odBoxOk 3
      ⟨1303, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_5 :
    pcp063_odBoxOk 3
      ⟨1311, 1319, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_6 :
    pcp063_odBoxOk 3
      ⟨1319, 1327, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_7 :
    pcp063_odBoxOk 3
      ⟨1327, 1335, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_8 :
    pcp063_odBoxOk 3
      ⟨1335, 1343, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_9 :
    pcp063_odBoxOk 3
      ⟨1343, 1351, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_10 :
    pcp063_odBoxOk 3
      ⟨1351, 1359, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_11 :
    pcp063_odBoxOk 3
      ⟨1359, 1367, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_12 :
    pcp063_odBoxOk 3
      ⟨1367, 1383, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_13 :
    pcp063_odBoxOk 3
      ⟨1383, 1399, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_14 :
    pcp063_odBoxOk 3
      ⟨1399, 1415, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_15 :
    pcp063_odBoxOk 3
      ⟨1415, 1431, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_16 :
    pcp063_odBoxOk 3
      ⟨1431, 1447, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_17 :
    pcp063_odBoxOk 3
      ⟨1447, 1463, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_18 :
    pcp063_odBoxOk 3
      ⟨1463, 1479, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_19 :
    pcp063_odBoxOk 3
      ⟨1479, 1495, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_20 :
    pcp063_odBoxOk 3
      ⟨1495, 1511, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_21 :
    pcp063_odBoxOk 3
      ⟨1511, 1527, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_22 :
    pcp063_odBoxOk 3
      ⟨1527, 1543, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_23 :
    pcp063_odBoxOk 3
      ⟨1543, 1559, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_24 :
    pcp063_odBoxOk 3
      ⟨1559, 1575, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_25 :
    pcp063_odBoxOk 3
      ⟨1575, 1591, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_26 :
    pcp063_odBoxOk 3
      ⟨1591, 1607, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_27 :
    pcp063_odBoxOk 3
      ⟨1607, 1623, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_28 :
    pcp063_odBoxOk 3
      ⟨1623, 1639, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_29 :
    pcp063_odBoxOk 3
      ⟨1639, 1655, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_30 :
    pcp063_odBoxOk 3
      ⟨1655, 1671, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_31 :
    pcp063_odBoxOk 3
      ⟨1671, 1687, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_32 :
    pcp063_odBoxOk 3
      ⟨1687, 1703, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_33 :
    pcp063_odBoxOk 3
      ⟨1703, 1719, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_34 :
    pcp063_odBoxOk 3
      ⟨1719, 1735, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_35 :
    pcp063_odBoxOk 3
      ⟨1735, 1751, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_36 :
    pcp063_odBoxOk 3
      ⟨1751, 1767, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_37 :
    pcp063_odBoxOk 3
      ⟨1767, 1783, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_38 :
    pcp063_odBoxOk 3
      ⟨1783, 1799, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_39 :
    pcp063_odBoxOk 3
      ⟨1799, 1815, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_40 :
    pcp063_odBoxOk 3
      ⟨1815, 1831, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_41 :
    pcp063_odBoxOk 3
      ⟨1831, 1847, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_42 :
    pcp063_odBoxOk 3
      ⟨1847, 1863, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_43 :
    pcp063_odBoxOk 3
      ⟨1863, 1879, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_44 :
    pcp063_odBoxOk 3
      ⟨1879, 1895, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_45 :
    pcp063_odBoxOk 3
      ⟨1895, 1911, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_46 :
    pcp063_odBoxOk 3
      ⟨1911, 1927, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_47 :
    pcp063_odBoxOk 3
      ⟨1927, 1943, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_48 :
    pcp063_odBoxOk 3
      ⟨1943, 1959, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_49 :
    pcp063_odBoxOk 3
      ⟨1959, 1975, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_50 :
    pcp063_odBoxOk 3
      ⟨1975, 1991, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_51 :
    pcp063_odBoxOk 3
      ⟨1991, 2007, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_52 :
    pcp063_odBoxOk 3
      ⟨2007, 2023, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_53 :
    pcp063_odBoxOk 3
      ⟨2023, 2039, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_54 :
    pcp063_odBoxOk 3
      ⟨2039, 2055, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_55 :
    pcp063_odBoxOk 3
      ⟨2055, 2071, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_56 :
    pcp063_odBoxOk 3
      ⟨2071, 2087, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_57 :
    pcp063_odBoxOk 3
      ⟨2087, 2103, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_58 :
    pcp063_odBoxOk 3
      ⟨2103, 2119, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_59 :
    pcp063_odBoxOk 3
      ⟨2119, 2135, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_60 :
    pcp063_odBoxOk 3
      ⟨2135, 2151, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_61 :
    pcp063_odBoxOk 3
      ⟨2151, 2167, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_62 :
    pcp063_odBoxOk 3
      ⟨2167, 2183, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_63 :
    pcp063_odBoxOk 3
      ⟨2183, 2199, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_64 :
    pcp063_odBoxOk 3
      ⟨2199, 2215, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_65 :
    pcp063_odBoxOk 3
      ⟨2215, 2231, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_66 :
    pcp063_odBoxOk 3
      ⟨2231, 2263, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_67 :
    pcp063_odBoxOk 3
      ⟨2263, 2295, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_68 :
    pcp063_odBoxOk 3
      ⟨2295, 2327, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_69 :
    pcp063_odBoxOk 3
      ⟨2327, 2359, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_70 :
    pcp063_odBoxOk 3
      ⟨2359, 2391, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_71 :
    pcp063_odBoxOk 3
      ⟨2391, 2423, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_72 :
    pcp063_odBoxOk 3
      ⟨2423, 2455, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_73 :
    pcp063_odBoxOk 3
      ⟨2455, 2487, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_74 :
    pcp063_odBoxOk 3
      ⟨2487, 2519, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_75 :
    pcp063_odBoxOk 3
      ⟨2519, 2551, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_76 :
    pcp063_odBoxOk 3
      ⟨2551, 2583, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_77 :
    pcp063_odBoxOk 3
      ⟨2583, 2615, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_78 :
    pcp063_odBoxOk 3
      ⟨2615, 2647, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_79 :
    pcp063_odBoxOk 3
      ⟨2647, 2711, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_80 :
    pcp063_odBoxOk 3
      ⟨2711, 2775, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_81 :
    pcp063_odBoxOk 3
      ⟨2775, 2839, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_82 :
    pcp063_odBoxOk 3
      ⟨2839, 2903, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_83 :
    pcp063_odBoxOk 3
      ⟨2903, 2967, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_84 :
    pcp063_odBoxOk 3
      ⟨2967, 3031, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_85 :
    pcp063_odBoxOk 3
      ⟨3031, 3095, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_86 :
    pcp063_odBoxOk 3
      ⟨3095, 3159, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_87 :
    pcp063_odBoxOk 3
      ⟨3159, 3223, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_88 :
    pcp063_odBoxOk 3
      ⟨3223, 3287, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_89 :
    pcp063_odBoxOk 3
      ⟨3287, 3351, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_90 :
    pcp063_odBoxOk 3
      ⟨3351, 3415, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_91 :
    pcp063_odBoxOk 3
      ⟨3415, 3479, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_92 :
    pcp063_odBoxOk 3
      ⟨3479, 3607, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_93 :
    pcp063_odBoxOk 3
      ⟨3607, 3735, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_94 :
    pcp063_odBoxOk 3
      ⟨3735, 3863, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_95 :
    pcp063_odBoxOk 3
      ⟨3863, 3991, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_96 :
    pcp063_odBoxOk 3
      ⟨3991, 4119, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_97 :
    pcp063_odBoxOk 3
      ⟨4119, 4247, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_98 :
    pcp063_odBoxOk 3
      ⟨4247, 4375, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_99 :
    pcp063_odBoxOk 3
      ⟨4375, 4503, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_100 :
    pcp063_odBoxOk 3
      ⟨4503, 4631, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_101 :
    pcp063_odBoxOk 3
      ⟨4631, 4759, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_102 :
    pcp063_odBoxOk 3
      ⟨4759, 4887, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_103 :
    pcp063_odBoxOk 3
      ⟨4887, 5015, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_104 :
    pcp063_odBoxOk 3
      ⟨5015, 5271, 256, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_105 :
    pcp063_odBoxOk 3
      ⟨5271, 5527, 256, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_106 :
    pcp063_odBoxOk 3
      ⟨5527, 5783, 256, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_107 :
    pcp063_odBoxOk 3
      ⟨5783, 6039, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_108 :
    pcp063_odBoxOk 3
      ⟨6039, 6295, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_109 :
    pcp063_odBoxOk 3
      ⟨6295, 6551, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_110 :
    pcp063_odBoxOk 3
      ⟨6551, 6807, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_111 :
    pcp063_odBoxOk 3
      ⟨6807, 7063, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_112 :
    pcp063_odBoxOk 3
      ⟨7063, 7319, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_113 :
    pcp063_odBoxOk 3
      ⟨7319, 7575, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_114 :
    pcp063_odBoxOk 3
      ⟨7575, 7831, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_115 :
    pcp063_odBoxOk 3
      ⟨7831, 8087, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_116 :
    pcp063_odBoxOk 3
      ⟨8087, 8343, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_117 :
    pcp063_odBoxOk 3
      ⟨8343, 8855, 256, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_118 :
    pcp063_odBoxOk 3
      ⟨8855, 9367, 256, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_119 :
    pcp063_odBoxOk 3
      ⟨9367, 9879, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_120 :
    pcp063_odBoxOk 3
      ⟨9879, 10391, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_121 :
    pcp063_odBoxOk 3
      ⟨10391, 10903, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_122 :
    pcp063_odBoxOk 3
      ⟨10903, 11415, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_123 :
    pcp063_odBoxOk 3
      ⟨22830, 23703, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od3_s1_124 :
    pcp063_odBoxOk 3
      ⟨23703, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp063_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨1285, 1287, 256, 43, 14, 1, false⟩, ⟨1287, 1291, 256, 43, 14, 1, false⟩,
   ⟨1291, 1295, 256, 43, 13, 1, false⟩, ⟨1295, 1303, 256, 43, 14, 1, false⟩,
   ⟨1303, 1311, 256, 43, 12, 1, false⟩, ⟨1311, 1319, 256, 43, 12, 1, false⟩,
   ⟨1319, 1327, 256, 43, 12, 1, false⟩, ⟨1327, 1335, 256, 43, 11, 1, false⟩,
   ⟨1335, 1343, 256, 43, 11, 1, false⟩, ⟨1343, 1351, 256, 43, 11, 1, false⟩,
   ⟨1351, 1359, 256, 43, 11, 1, false⟩, ⟨1359, 1367, 256, 43, 10, 1, false⟩,
   ⟨1367, 1383, 256, 43, 13, 1, false⟩, ⟨1383, 1399, 256, 43, 12, 1, false⟩,
   ⟨1399, 1415, 256, 43, 11, 1, false⟩, ⟨1415, 1431, 256, 43, 11, 1, false⟩,
   ⟨1431, 1447, 256, 43, 11, 1, false⟩, ⟨1447, 1463, 256, 43, 11, 1, false⟩,
   ⟨1463, 1479, 256, 43, 10, 1, false⟩, ⟨1479, 1495, 256, 43, 10, 1, false⟩,
   ⟨1495, 1511, 256, 43, 10, 1, false⟩, ⟨1511, 1527, 256, 43, 10, 1, false⟩,
   ⟨1527, 1543, 256, 43, 10, 1, false⟩, ⟨1543, 1559, 256, 42, 10, 1, false⟩,
   ⟨1559, 1575, 256, 42, 10, 1, false⟩, ⟨1575, 1591, 256, 42, 10, 1, false⟩,
   ⟨1591, 1607, 256, 42, 10, 1, false⟩, ⟨1607, 1623, 256, 42, 10, 1, false⟩,
   ⟨1623, 1639, 256, 42, 10, 1, false⟩, ⟨1639, 1655, 256, 42, 10, 1, false⟩,
   ⟨1655, 1671, 256, 42, 10, 1, false⟩, ⟨1671, 1687, 256, 42, 10, 1, false⟩,
   ⟨1687, 1703, 256, 42, 10, 1, false⟩, ⟨1703, 1719, 256, 42, 10, 1, false⟩,
   ⟨1719, 1735, 256, 42, 10, 1, false⟩, ⟨1735, 1751, 256, 42, 10, 1, false⟩,
   ⟨1751, 1767, 256, 42, 10, 1, false⟩, ⟨1767, 1783, 256, 42, 10, 1, false⟩,
   ⟨1783, 1799, 256, 42, 10, 1, false⟩, ⟨1799, 1815, 256, 41, 10, 1, false⟩,
   ⟨1815, 1831, 256, 41, 10, 1, false⟩, ⟨1831, 1847, 256, 41, 10, 1, false⟩,
   ⟨1847, 1863, 256, 41, 10, 1, false⟩, ⟨1863, 1879, 256, 41, 10, 1, false⟩,
   ⟨1879, 1895, 256, 41, 11, 1, false⟩, ⟨1895, 1911, 256, 41, 11, 1, false⟩,
   ⟨1911, 1927, 256, 41, 11, 1, false⟩, ⟨1927, 1943, 256, 41, 11, 1, false⟩,
   ⟨1943, 1959, 256, 41, 11, 1, false⟩, ⟨1959, 1975, 256, 41, 10, 1, false⟩,
   ⟨1975, 1991, 256, 41, 10, 1, false⟩, ⟨1991, 2007, 256, 41, 10, 1, false⟩,
   ⟨2007, 2023, 256, 41, 10, 1, false⟩, ⟨2023, 2039, 256, 41, 10, 1, false⟩,
   ⟨2039, 2055, 256, 41, 9, 1, false⟩, ⟨2055, 2071, 256, 40, 9, 1, false⟩,
   ⟨2071, 2087, 256, 40, 9, 1, false⟩, ⟨2087, 2103, 256, 40, 9, 1, false⟩,
   ⟨2103, 2119, 256, 40, 9, 1, false⟩, ⟨2119, 2135, 256, 40, 9, 1, false⟩]
def pcp063_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨2135, 2151, 256, 40, 8, 1, false⟩, ⟨2151, 2167, 256, 40, 8, 1, false⟩,
   ⟨2167, 2183, 256, 40, 8, 1, false⟩, ⟨2183, 2199, 256, 40, 8, 1, false⟩,
   ⟨2199, 2215, 256, 40, 8, 1, false⟩, ⟨2215, 2231, 256, 40, 8, 1, false⟩,
   ⟨2231, 2263, 256, 40, 10, 1, false⟩, ⟨2263, 2295, 256, 40, 9, 1, false⟩,
   ⟨2295, 2327, 256, 40, 8, 1, false⟩, ⟨2327, 2359, 256, 39, 8, 1, false⟩,
   ⟨2359, 2391, 256, 39, 8, 1, false⟩, ⟨2391, 2423, 256, 39, 7, 1, false⟩,
   ⟨2423, 2455, 256, 39, 7, 1, false⟩, ⟨2455, 2487, 256, 39, 7, 1, false⟩,
   ⟨2487, 2519, 256, 39, 7, 1, false⟩, ⟨2519, 2551, 256, 39, 7, 1, false⟩,
   ⟨2551, 2583, 256, 39, 7, 1, false⟩, ⟨2583, 2615, 256, 38, 6, 1, false⟩,
   ⟨2615, 2647, 256, 38, 6, 1, false⟩, ⟨2647, 2711, 256, 38, 10, 1, false⟩,
   ⟨2711, 2775, 256, 38, 8, 1, false⟩, ⟨2775, 2839, 256, 38, 7, 1, false⟩,
   ⟨2839, 2903, 256, 37, 7, 1, false⟩, ⟨2903, 2967, 256, 37, 6, 1, false⟩,
   ⟨2967, 3031, 256, 37, 6, 1, false⟩, ⟨3031, 3095, 256, 37, 6, 1, false⟩,
   ⟨3095, 3159, 256, 36, 6, 1, false⟩, ⟨3159, 3223, 256, 36, 5, 1, false⟩,
   ⟨3223, 3287, 256, 36, 5, 1, false⟩, ⟨3287, 3351, 256, 36, 5, 1, false⟩,
   ⟨3351, 3415, 256, 35, 5, 1, false⟩, ⟨3415, 3479, 256, 35, 5, 1, false⟩,
   ⟨3479, 3607, 256, 35, 8, 1, false⟩, ⟨3607, 3735, 256, 34, 6, 1, false⟩,
   ⟨3735, 3863, 256, 34, 6, 1, false⟩, ⟨3863, 3991, 256, 33, 6, 1, false⟩,
   ⟨3991, 4119, 256, 33, 5, 1, false⟩, ⟨4119, 4247, 256, 32, 5, 1, false⟩,
   ⟨4247, 4375, 256, 32, 5, 1, false⟩, ⟨4375, 4503, 256, 31, 5, 1, false⟩,
   ⟨4503, 4631, 256, 31, 5, 1, false⟩, ⟨4631, 4759, 256, 30, 7, 0, false⟩,
   ⟨4759, 4887, 256, 30, 6, 0, false⟩, ⟨4887, 5015, 256, 29, 5, 0, false⟩,
   ⟨5015, 5271, 256, 29, 7, 1, false⟩, ⟨5271, 5527, 256, 28, 6, 1, false⟩,
   ⟨5527, 5783, 256, 27, 6, 1, false⟩, ⟨5783, 6039, 256, 26, 6, 0, false⟩,
   ⟨6039, 6295, 256, 25, 5, 0, false⟩, ⟨6295, 6551, 256, 24, 5, 0, false⟩,
   ⟨6551, 6807, 256, 23, 5, 0, false⟩, ⟨6807, 7063, 256, 22, 5, 0, false⟩,
   ⟨7063, 7319, 256, 21, 4, 0, false⟩, ⟨7319, 7575, 256, 20, 4, 0, false⟩,
   ⟨7575, 7831, 256, 19, 4, 0, false⟩, ⟨7831, 8087, 256, 18, 4, 0, false⟩,
   ⟨8087, 8343, 256, 17, 4, 0, false⟩, ⟨8343, 8855, 256, 16, 6, 1, false⟩,
   ⟨8855, 9367, 256, 14, 6, 0, false⟩, ⟨9367, 9879, 256, 12, 5, 0, false⟩]
def pcp063_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨9879, 10391, 256, 10, 5, 0, false⟩, ⟨10391, 10903, 256, 8, 5, 0, false⟩,
   ⟨10903, 11415, 256, 6, 4, 0, false⟩, ⟨22830, 23703, 512, 4, 4, 0, false⟩,
   ⟨23703, 24576, 512, 2, 2, 0, false⟩]
def pcp063_od3_s1_boxes : List OddFastBox :=
  pcp063_od3_s1_boxes_c0 ++ pcp063_od3_s1_boxes_c1 ++ pcp063_od3_s1_boxes_c2
private theorem pcp063_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 3 48 1 24576 512
      2135 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 3 48 1 24576 512
      1285 256 (pcp063_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_59 <|
  hr
private theorem pcp063_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 3 48 1 24576 512
      9879 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 3 48 1 24576 512
      2135 256 (pcp063_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_119 <|
  hr
private theorem pcp063_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 3 48 1 24576 512
      9879 256 pcp063_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od3_s1_124 <|
  checkOddSegFast_nil (by decide)
theorem pcp063_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 3 48 1 24576 512
      1285 256 pcp063_od3_s1_boxes = true :=
  pcp063_od3_s1_ok_s0 <|
  pcp063_od3_s1_ok_s1 <|
  pcp063_od3_s1_ok_last

theorem pcp063_od3_s1 :
    OnRect 1027 1030 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp063_alpha 48 1 3
        1285 256 24576 512) :=
  pcp063_oddSeg 3 1285 256 (by decide) 24576 512 (by decide)
    pcp063_od3_s1_boxes rfl pcp063_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
