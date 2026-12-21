/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP028Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[541/400,34/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp028_od2_s0_0 :
    pcp028_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od2_s0_1 :
    pcp028_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od2_s0_2 :
    pcp028_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od2_s0_3 :
    pcp028_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od2_s0_4 :
    pcp028_odBoxOk 2
      ⟨104, 105, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od2_s0_5 :
    pcp028_odBoxOk 2
      ⟨210, 211, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od2_s0_6 :
    pcp028_odBoxOk 2
      ⟨211, 212, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od2_s0_7 :
    pcp028_odBoxOk 2
      ⟨848, 849, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp028_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩,
   ⟨51, 52, 16, 45, 13, 1, true⟩, ⟨104, 105, 32, 45, 13, 1, true⟩,
   ⟨210, 211, 64, 45, 13, 1, true⟩, ⟨211, 212, 64, 45, 15, 1, true⟩,
   ⟨848, 849, 256, 51, 15, 4, true⟩]
theorem pcp028_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 2 48 1 849 256 48 16 pcp028_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp028_od2_s0 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 2
        48 16 849 256) :=
  pcp028_oddSeg 2 48 16 (by decide) 849 256 (by decide)
    pcp028_od2_s0_boxes rfl pcp028_od2_s0_ok

theorem pcp028_od2_s1_0 :
    pcp028_odBoxOk 2
      ⟨1377, 1379, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_1 :
    pcp028_odBoxOk 2
      ⟨1379, 1383, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_2 :
    pcp028_odBoxOk 2
      ⟨1383, 1387, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_3 :
    pcp028_odBoxOk 2
      ⟨1387, 1391, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_4 :
    pcp028_odBoxOk 2
      ⟨1391, 1399, 256, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_5 :
    pcp028_odBoxOk 2
      ⟨1399, 1407, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_6 :
    pcp028_odBoxOk 2
      ⟨1407, 1415, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_7 :
    pcp028_odBoxOk 2
      ⟨1415, 1423, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_8 :
    pcp028_odBoxOk 2
      ⟨1423, 1431, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_9 :
    pcp028_odBoxOk 2
      ⟨1431, 1439, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_10 :
    pcp028_odBoxOk 2
      ⟨1439, 1447, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_11 :
    pcp028_odBoxOk 2
      ⟨1447, 1455, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_12 :
    pcp028_odBoxOk 2
      ⟨1455, 1463, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_13 :
    pcp028_odBoxOk 2
      ⟨1463, 1471, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_14 :
    pcp028_odBoxOk 2
      ⟨1471, 1479, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_15 :
    pcp028_odBoxOk 2
      ⟨1479, 1487, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_16 :
    pcp028_odBoxOk 2
      ⟨1487, 1495, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_17 :
    pcp028_odBoxOk 2
      ⟨1495, 1511, 256, 43, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_18 :
    pcp028_odBoxOk 2
      ⟨1511, 1527, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_19 :
    pcp028_odBoxOk 2
      ⟨1527, 1543, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_20 :
    pcp028_odBoxOk 2
      ⟨1543, 1559, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_21 :
    pcp028_odBoxOk 2
      ⟨1559, 1575, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_22 :
    pcp028_odBoxOk 2
      ⟨1575, 1591, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_23 :
    pcp028_odBoxOk 2
      ⟨1591, 1607, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_24 :
    pcp028_odBoxOk 2
      ⟨1607, 1623, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_25 :
    pcp028_odBoxOk 2
      ⟨1623, 1639, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_26 :
    pcp028_odBoxOk 2
      ⟨1639, 1655, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_27 :
    pcp028_odBoxOk 2
      ⟨1655, 1671, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_28 :
    pcp028_odBoxOk 2
      ⟨1671, 1687, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_29 :
    pcp028_odBoxOk 2
      ⟨1687, 1703, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_30 :
    pcp028_odBoxOk 2
      ⟨1703, 1719, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_31 :
    pcp028_odBoxOk 2
      ⟨1719, 1735, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_32 :
    pcp028_odBoxOk 2
      ⟨1735, 1751, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_33 :
    pcp028_odBoxOk 2
      ⟨1751, 1767, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_34 :
    pcp028_odBoxOk 2
      ⟨1767, 1783, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_35 :
    pcp028_odBoxOk 2
      ⟨1783, 1799, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_36 :
    pcp028_odBoxOk 2
      ⟨1799, 1815, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_37 :
    pcp028_odBoxOk 2
      ⟨1815, 1831, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_38 :
    pcp028_odBoxOk 2
      ⟨1831, 1847, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_39 :
    pcp028_odBoxOk 2
      ⟨1847, 1863, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_40 :
    pcp028_odBoxOk 2
      ⟨1863, 1879, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_41 :
    pcp028_odBoxOk 2
      ⟨1879, 1895, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_42 :
    pcp028_odBoxOk 2
      ⟨1895, 1911, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_43 :
    pcp028_odBoxOk 2
      ⟨1911, 1927, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_44 :
    pcp028_odBoxOk 2
      ⟨1927, 1943, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_45 :
    pcp028_odBoxOk 2
      ⟨1943, 1959, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_46 :
    pcp028_odBoxOk 2
      ⟨1959, 1975, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_47 :
    pcp028_odBoxOk 2
      ⟨1975, 1991, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_48 :
    pcp028_odBoxOk 2
      ⟨1991, 2007, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_49 :
    pcp028_odBoxOk 2
      ⟨2007, 2023, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_50 :
    pcp028_odBoxOk 2
      ⟨2023, 2039, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_51 :
    pcp028_odBoxOk 2
      ⟨2039, 2055, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_52 :
    pcp028_odBoxOk 2
      ⟨2055, 2071, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_53 :
    pcp028_odBoxOk 2
      ⟨2071, 2087, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_54 :
    pcp028_odBoxOk 2
      ⟨2087, 2103, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_55 :
    pcp028_odBoxOk 2
      ⟨2103, 2119, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_56 :
    pcp028_odBoxOk 2
      ⟨2119, 2135, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_57 :
    pcp028_odBoxOk 2
      ⟨2135, 2151, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_58 :
    pcp028_odBoxOk 2
      ⟨2151, 2167, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_59 :
    pcp028_odBoxOk 2
      ⟨2167, 2183, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_60 :
    pcp028_odBoxOk 2
      ⟨2183, 2199, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_61 :
    pcp028_odBoxOk 2
      ⟨2199, 2215, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_62 :
    pcp028_odBoxOk 2
      ⟨2215, 2231, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_63 :
    pcp028_odBoxOk 2
      ⟨2231, 2247, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_64 :
    pcp028_odBoxOk 2
      ⟨2247, 2263, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_65 :
    pcp028_odBoxOk 2
      ⟨2263, 2295, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_66 :
    pcp028_odBoxOk 2
      ⟨2295, 2327, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_67 :
    pcp028_odBoxOk 2
      ⟨2327, 2359, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_68 :
    pcp028_odBoxOk 2
      ⟨2359, 2391, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_69 :
    pcp028_odBoxOk 2
      ⟨2391, 2423, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_70 :
    pcp028_odBoxOk 2
      ⟨2423, 2455, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_71 :
    pcp028_odBoxOk 2
      ⟨2455, 2487, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_72 :
    pcp028_odBoxOk 2
      ⟨2487, 2519, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_73 :
    pcp028_odBoxOk 2
      ⟨2519, 2551, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_74 :
    pcp028_odBoxOk 2
      ⟨2551, 2583, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_75 :
    pcp028_odBoxOk 2
      ⟨2583, 2615, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_76 :
    pcp028_odBoxOk 2
      ⟨2615, 2647, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_77 :
    pcp028_odBoxOk 2
      ⟨2647, 2679, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_78 :
    pcp028_odBoxOk 2
      ⟨2679, 2711, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_79 :
    pcp028_odBoxOk 2
      ⟨2711, 2743, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_80 :
    pcp028_odBoxOk 2
      ⟨2743, 2775, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_81 :
    pcp028_odBoxOk 2
      ⟨2775, 2807, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_82 :
    pcp028_odBoxOk 2
      ⟨2807, 2839, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_83 :
    pcp028_odBoxOk 2
      ⟨2839, 2871, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_84 :
    pcp028_odBoxOk 2
      ⟨2871, 2903, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_85 :
    pcp028_odBoxOk 2
      ⟨2903, 2935, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_86 :
    pcp028_odBoxOk 2
      ⟨2935, 2967, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_87 :
    pcp028_odBoxOk 2
      ⟨2967, 3031, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_88 :
    pcp028_odBoxOk 2
      ⟨3031, 3095, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_89 :
    pcp028_odBoxOk 2
      ⟨3095, 3159, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_90 :
    pcp028_odBoxOk 2
      ⟨3159, 3223, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_91 :
    pcp028_odBoxOk 2
      ⟨3223, 3287, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_92 :
    pcp028_odBoxOk 2
      ⟨3287, 3351, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_93 :
    pcp028_odBoxOk 2
      ⟨3351, 3415, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_94 :
    pcp028_odBoxOk 2
      ⟨3415, 3479, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_95 :
    pcp028_odBoxOk 2
      ⟨3479, 3543, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_96 :
    pcp028_odBoxOk 2
      ⟨3543, 3607, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_97 :
    pcp028_odBoxOk 2
      ⟨3607, 3671, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_98 :
    pcp028_odBoxOk 2
      ⟨3671, 3735, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_99 :
    pcp028_odBoxOk 2
      ⟨3735, 3799, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_100 :
    pcp028_odBoxOk 2
      ⟨3799, 3863, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_101 :
    pcp028_odBoxOk 2
      ⟨3863, 3927, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_102 :
    pcp028_odBoxOk 2
      ⟨3927, 3991, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_103 :
    pcp028_odBoxOk 2
      ⟨3991, 4055, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_104 :
    pcp028_odBoxOk 2
      ⟨4055, 4183, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_105 :
    pcp028_odBoxOk 2
      ⟨4183, 4311, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_106 :
    pcp028_odBoxOk 2
      ⟨4311, 4439, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_107 :
    pcp028_odBoxOk 2
      ⟨4439, 4567, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_108 :
    pcp028_odBoxOk 2
      ⟨4567, 4695, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_109 :
    pcp028_odBoxOk 2
      ⟨4695, 4823, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_110 :
    pcp028_odBoxOk 2
      ⟨4823, 4951, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_111 :
    pcp028_odBoxOk 2
      ⟨4951, 5079, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_112 :
    pcp028_odBoxOk 2
      ⟨5079, 5207, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_113 :
    pcp028_odBoxOk 2
      ⟨5207, 5335, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_114 :
    pcp028_odBoxOk 2
      ⟨5335, 5463, 256, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_115 :
    pcp028_odBoxOk 2
      ⟨5463, 5591, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_116 :
    pcp028_odBoxOk 2
      ⟨5591, 5719, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_117 :
    pcp028_odBoxOk 2
      ⟨5719, 5847, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_118 :
    pcp028_odBoxOk 2
      ⟨5847, 5975, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_119 :
    pcp028_odBoxOk 2
      ⟨5975, 6103, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_120 :
    pcp028_odBoxOk 2
      ⟨6103, 6359, 256, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_121 :
    pcp028_odBoxOk 2
      ⟨6359, 6615, 256, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_122 :
    pcp028_odBoxOk 2
      ⟨6615, 6871, 256, 23, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_123 :
    pcp028_odBoxOk 2
      ⟨6871, 7127, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_124 :
    pcp028_odBoxOk 2
      ⟨7127, 7383, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_125 :
    pcp028_odBoxOk 2
      ⟨7383, 7639, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_126 :
    pcp028_odBoxOk 2
      ⟨7639, 7895, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_127 :
    pcp028_odBoxOk 2
      ⟨7895, 8151, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_128 :
    pcp028_odBoxOk 2
      ⟨8151, 8407, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_129 :
    pcp028_odBoxOk 2
      ⟨8407, 8663, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_130 :
    pcp028_odBoxOk 2
      ⟨8663, 8919, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_131 :
    pcp028_odBoxOk 2
      ⟨8919, 9175, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_132 :
    pcp028_odBoxOk 2
      ⟨9175, 9431, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_133 :
    pcp028_odBoxOk 2
      ⟨9431, 9687, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_134 :
    pcp028_odBoxOk 2
      ⟨9687, 9943, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_135 :
    pcp028_odBoxOk 2
      ⟨9943, 10455, 256, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_136 :
    pcp028_odBoxOk 2
      ⟨10455, 10967, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_137 :
    pcp028_odBoxOk 2
      ⟨10967, 11479, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_138 :
    pcp028_odBoxOk 2
      ⟨22958, 23767, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od2_s1_139 :
    pcp028_odBoxOk 2
      ⟨23767, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp028_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨1377, 1379, 256, 43, 15, 1, false⟩, ⟨1379, 1383, 256, 43, 15, 1, false⟩,
   ⟨1383, 1387, 256, 43, 13, 1, false⟩, ⟨1387, 1391, 256, 43, 12, 1, false⟩,
   ⟨1391, 1399, 256, 43, 15, 2, false⟩, ⟨1399, 1407, 256, 43, 13, 1, false⟩,
   ⟨1407, 1415, 256, 43, 11, 1, false⟩, ⟨1415, 1423, 256, 43, 11, 1, false⟩,
   ⟨1423, 1431, 256, 43, 11, 1, false⟩, ⟨1431, 1439, 256, 43, 11, 1, false⟩,
   ⟨1439, 1447, 256, 43, 11, 1, false⟩, ⟨1447, 1455, 256, 43, 11, 1, false⟩,
   ⟨1455, 1463, 256, 43, 10, 1, false⟩, ⟨1463, 1471, 256, 43, 10, 1, false⟩,
   ⟨1471, 1479, 256, 43, 10, 1, false⟩, ⟨1479, 1487, 256, 43, 10, 1, false⟩,
   ⟨1487, 1495, 256, 43, 9, 1, false⟩, ⟨1495, 1511, 256, 43, 14, 2, false⟩,
   ⟨1511, 1527, 256, 43, 12, 1, false⟩, ⟨1527, 1543, 256, 43, 11, 1, false⟩,
   ⟨1543, 1559, 256, 42, 11, 1, false⟩, ⟨1559, 1575, 256, 42, 11, 1, false⟩,
   ⟨1575, 1591, 256, 42, 10, 1, false⟩, ⟨1591, 1607, 256, 42, 10, 1, false⟩,
   ⟨1607, 1623, 256, 42, 9, 1, false⟩, ⟨1623, 1639, 256, 42, 9, 1, false⟩,
   ⟨1639, 1655, 256, 42, 9, 1, false⟩, ⟨1655, 1671, 256, 42, 9, 1, false⟩,
   ⟨1671, 1687, 256, 42, 9, 1, false⟩, ⟨1687, 1703, 256, 42, 9, 1, false⟩,
   ⟨1703, 1719, 256, 42, 9, 1, false⟩, ⟨1719, 1735, 256, 42, 9, 1, false⟩,
   ⟨1735, 1751, 256, 42, 9, 1, false⟩, ⟨1751, 1767, 256, 42, 9, 1, false⟩,
   ⟨1767, 1783, 256, 42, 9, 1, false⟩, ⟨1783, 1799, 256, 42, 9, 1, false⟩,
   ⟨1799, 1815, 256, 41, 9, 1, false⟩, ⟨1815, 1831, 256, 41, 9, 1, false⟩,
   ⟨1831, 1847, 256, 41, 9, 1, false⟩, ⟨1847, 1863, 256, 41, 9, 1, false⟩,
   ⟨1863, 1879, 256, 41, 9, 1, false⟩, ⟨1879, 1895, 256, 41, 9, 1, false⟩,
   ⟨1895, 1911, 256, 41, 8, 1, false⟩, ⟨1911, 1927, 256, 41, 8, 1, false⟩,
   ⟨1927, 1943, 256, 41, 8, 1, false⟩, ⟨1943, 1959, 256, 41, 8, 1, false⟩,
   ⟨1959, 1975, 256, 41, 8, 1, false⟩, ⟨1975, 1991, 256, 41, 8, 1, false⟩,
   ⟨1991, 2007, 256, 41, 7, 1, false⟩, ⟨2007, 2023, 256, 41, 7, 1, false⟩,
   ⟨2023, 2039, 256, 41, 7, 1, false⟩, ⟨2039, 2055, 256, 41, 7, 1, false⟩,
   ⟨2055, 2071, 256, 40, 7, 1, false⟩, ⟨2071, 2087, 256, 40, 7, 1, false⟩,
   ⟨2087, 2103, 256, 40, 7, 1, false⟩, ⟨2103, 2119, 256, 40, 7, 1, false⟩,
   ⟨2119, 2135, 256, 40, 7, 1, false⟩, ⟨2135, 2151, 256, 40, 7, 1, false⟩,
   ⟨2151, 2167, 256, 40, 7, 1, false⟩, ⟨2167, 2183, 256, 40, 7, 1, false⟩]
def pcp028_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨2183, 2199, 256, 40, 7, 1, false⟩, ⟨2199, 2215, 256, 40, 7, 1, false⟩,
   ⟨2215, 2231, 256, 40, 7, 1, false⟩, ⟨2231, 2247, 256, 40, 7, 1, false⟩,
   ⟨2247, 2263, 256, 40, 7, 1, false⟩, ⟨2263, 2295, 256, 40, 10, 1, false⟩,
   ⟨2295, 2327, 256, 40, 9, 1, false⟩, ⟨2327, 2359, 256, 39, 9, 1, false⟩,
   ⟨2359, 2391, 256, 39, 8, 1, false⟩, ⟨2391, 2423, 256, 39, 7, 1, false⟩,
   ⟨2423, 2455, 256, 39, 7, 1, false⟩, ⟨2455, 2487, 256, 39, 7, 1, false⟩,
   ⟨2487, 2519, 256, 39, 7, 1, false⟩, ⟨2519, 2551, 256, 39, 7, 1, false⟩,
   ⟨2551, 2583, 256, 39, 7, 1, false⟩, ⟨2583, 2615, 256, 38, 7, 1, false⟩,
   ⟨2615, 2647, 256, 38, 7, 1, false⟩, ⟨2647, 2679, 256, 38, 7, 1, false⟩,
   ⟨2679, 2711, 256, 38, 7, 1, false⟩, ⟨2711, 2743, 256, 38, 6, 1, false⟩,
   ⟨2743, 2775, 256, 38, 6, 1, false⟩, ⟨2775, 2807, 256, 38, 6, 1, false⟩,
   ⟨2807, 2839, 256, 38, 5, 1, false⟩, ⟨2839, 2871, 256, 37, 5, 1, false⟩,
   ⟨2871, 2903, 256, 37, 5, 1, false⟩, ⟨2903, 2935, 256, 37, 5, 1, false⟩,
   ⟨2935, 2967, 256, 37, 5, 1, false⟩, ⟨2967, 3031, 256, 37, 9, 1, false⟩,
   ⟨3031, 3095, 256, 37, 7, 1, false⟩, ⟨3095, 3159, 256, 36, 7, 1, false⟩,
   ⟨3159, 3223, 256, 36, 7, 1, false⟩, ⟨3223, 3287, 256, 36, 6, 1, false⟩,
   ⟨3287, 3351, 256, 36, 5, 1, false⟩, ⟨3351, 3415, 256, 35, 5, 1, false⟩,
   ⟨3415, 3479, 256, 35, 5, 1, false⟩, ⟨3479, 3543, 256, 35, 5, 1, false⟩,
   ⟨3543, 3607, 256, 35, 5, 1, false⟩, ⟨3607, 3671, 256, 34, 5, 1, false⟩,
   ⟨3671, 3735, 256, 34, 5, 1, false⟩, ⟨3735, 3799, 256, 34, 5, 1, false⟩,
   ⟨3799, 3863, 256, 34, 5, 1, false⟩, ⟨3863, 3927, 256, 33, 5, 1, false⟩,
   ⟨3927, 3991, 256, 33, 5, 1, false⟩, ⟨3991, 4055, 256, 33, 5, 1, false⟩,
   ⟨4055, 4183, 256, 33, 7, 1, false⟩, ⟨4183, 4311, 256, 32, 6, 1, false⟩,
   ⟨4311, 4439, 256, 32, 5, 1, false⟩, ⟨4439, 4567, 256, 31, 5, 1, false⟩,
   ⟨4567, 4695, 256, 31, 5, 1, false⟩, ⟨4695, 4823, 256, 30, 5, 1, false⟩,
   ⟨4823, 4951, 256, 30, 5, 1, false⟩, ⟨4951, 5079, 256, 29, 5, 1, false⟩,
   ⟨5079, 5207, 256, 29, 5, 1, false⟩, ⟨5207, 5335, 256, 28, 5, 1, false⟩,
   ⟨5335, 5463, 256, 28, 4, 1, false⟩, ⟨5463, 5591, 256, 27, 6, 0, false⟩,
   ⟨5591, 5719, 256, 27, 5, 0, false⟩, ⟨5719, 5847, 256, 26, 5, 0, false⟩,
   ⟨5847, 5975, 256, 26, 5, 0, false⟩, ⟨5975, 6103, 256, 25, 5, 0, false⟩]
def pcp028_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨6103, 6359, 256, 25, 6, 1, false⟩, ⟨6359, 6615, 256, 24, 5, 1, false⟩,
   ⟨6615, 6871, 256, 23, 9, 0, false⟩, ⟨6871, 7127, 256, 22, 5, 0, false⟩,
   ⟨7127, 7383, 256, 21, 5, 0, false⟩, ⟨7383, 7639, 256, 20, 5, 0, false⟩,
   ⟨7639, 7895, 256, 19, 5, 0, false⟩, ⟨7895, 8151, 256, 18, 5, 0, false⟩,
   ⟨8151, 8407, 256, 17, 5, 0, false⟩, ⟨8407, 8663, 256, 16, 4, 0, false⟩,
   ⟨8663, 8919, 256, 15, 4, 0, false⟩, ⟨8919, 9175, 256, 14, 4, 0, false⟩,
   ⟨9175, 9431, 256, 13, 4, 0, false⟩, ⟨9431, 9687, 256, 12, 4, 0, false⟩,
   ⟨9687, 9943, 256, 11, 4, 0, false⟩, ⟨9943, 10455, 256, 10, 6, 1, false⟩,
   ⟨10455, 10967, 256, 8, 5, 0, false⟩, ⟨10967, 11479, 256, 6, 5, 0, false⟩,
   ⟨22958, 23767, 512, 4, 3, 0, false⟩, ⟨23767, 24576, 512, 2, 2, 0, false⟩]
def pcp028_od2_s1_boxes : List OddFastBox :=
  pcp028_od2_s1_boxes_c0 ++ pcp028_od2_s1_boxes_c1 ++ pcp028_od2_s1_boxes_c2
private theorem pcp028_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 2 48 1 24576 512
      2183 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 2 48 1 24576 512
      1377 256 (pcp028_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_59 <|
  hr
private theorem pcp028_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 2 48 1 24576 512
      6103 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 2 48 1 24576 512
      2183 256 (pcp028_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_119 <|
  hr
private theorem pcp028_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 2 48 1 24576 512
      6103 256 pcp028_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od2_s1_139 <|
  checkOddSegFast_nil (by decide)
theorem pcp028_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 2 48 1 24576 512
      1377 256 pcp028_od2_s1_boxes = true :=
  pcp028_od2_s1_ok_s0 <|
  pcp028_od2_s1_ok_s1 <|
  pcp028_od2_s1_ok_last

theorem pcp028_od2_s1 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 2
        1377 256 24576 512) :=
  pcp028_oddSeg 2 1377 256 (by decide) 24576 512 (by decide)
    pcp028_od2_s1_boxes rfl pcp028_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
