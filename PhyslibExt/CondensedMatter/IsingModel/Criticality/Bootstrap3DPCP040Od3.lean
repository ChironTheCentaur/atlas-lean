/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP040Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[101/80,509/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp040_od3_s0_0 :
    pcp040_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od3_s0_1 :
    pcp040_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od3_s0_2 :
    pcp040_odBoxOk 3
      ⟨130, 131, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od3_s0_3 :
    pcp040_odBoxOk 3
      ⟨131, 132, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp040_od3_s0_4 :
    pcp040_odBoxOk 3
      ⟨264, 265, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp040_od3_s0_5 :
    pcp040_odBoxOk 3
      ⟨530, 531, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp040_od3_s0_6 :
    pcp040_odBoxOk 3
      ⟨1062, 1063, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp040_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 14, 1, true⟩,
   ⟨130, 131, 32, 44, 16, 1, true⟩, ⟨131, 132, 32, 44, 14, 4, true⟩,
   ⟨264, 265, 64, 44, 14, 4, true⟩, ⟨530, 531, 128, 44, 15, 4, true⟩,
   ⟨1062, 1063, 256, 50, 16, 5, true⟩]
theorem pcp040_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 3 48 1 1063 256 128 32 pcp040_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp040_od3_s0 :
    OnRect 1027 1030 2525 2545 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 3
        128 32 1063 256) :=
  pcp040_oddSeg 3 128 32 (by decide) 1063 256 (by decide)
    pcp040_od3_s0_boxes rfl pcp040_od3_s0_ok

theorem pcp040_od3_s1_0 :
    pcp040_odBoxOk 3
      ⟨1267, 1269, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_1 :
    pcp040_odBoxOk 3
      ⟨1269, 1273, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_2 :
    pcp040_odBoxOk 3
      ⟨1273, 1277, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_3 :
    pcp040_odBoxOk 3
      ⟨1277, 1285, 256, 44, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_4 :
    pcp040_odBoxOk 3
      ⟨1285, 1293, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_5 :
    pcp040_odBoxOk 3
      ⟨1293, 1301, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_6 :
    pcp040_odBoxOk 3
      ⟨1301, 1309, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_7 :
    pcp040_odBoxOk 3
      ⟨1309, 1317, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_8 :
    pcp040_odBoxOk 3
      ⟨1317, 1325, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_9 :
    pcp040_odBoxOk 3
      ⟨1325, 1333, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_10 :
    pcp040_odBoxOk 3
      ⟨1333, 1341, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_11 :
    pcp040_odBoxOk 3
      ⟨1341, 1357, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_12 :
    pcp040_odBoxOk 3
      ⟨1357, 1373, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_13 :
    pcp040_odBoxOk 3
      ⟨1373, 1389, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_14 :
    pcp040_odBoxOk 3
      ⟨1389, 1405, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_15 :
    pcp040_odBoxOk 3
      ⟨1405, 1421, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_16 :
    pcp040_odBoxOk 3
      ⟨1421, 1437, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_17 :
    pcp040_odBoxOk 3
      ⟨1437, 1453, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_18 :
    pcp040_odBoxOk 3
      ⟨1453, 1469, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_19 :
    pcp040_odBoxOk 3
      ⟨1469, 1485, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_20 :
    pcp040_odBoxOk 3
      ⟨1485, 1501, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_21 :
    pcp040_odBoxOk 3
      ⟨1501, 1517, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_22 :
    pcp040_odBoxOk 3
      ⟨1517, 1533, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_23 :
    pcp040_odBoxOk 3
      ⟨1533, 1549, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_24 :
    pcp040_odBoxOk 3
      ⟨1549, 1565, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_25 :
    pcp040_odBoxOk 3
      ⟨1565, 1581, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_26 :
    pcp040_odBoxOk 3
      ⟨1581, 1597, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_27 :
    pcp040_odBoxOk 3
      ⟨1597, 1613, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_28 :
    pcp040_odBoxOk 3
      ⟨1613, 1629, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_29 :
    pcp040_odBoxOk 3
      ⟨1629, 1645, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_30 :
    pcp040_odBoxOk 3
      ⟨1645, 1661, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_31 :
    pcp040_odBoxOk 3
      ⟨1661, 1677, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_32 :
    pcp040_odBoxOk 3
      ⟨1677, 1693, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_33 :
    pcp040_odBoxOk 3
      ⟨1693, 1709, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_34 :
    pcp040_odBoxOk 3
      ⟨1709, 1725, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_35 :
    pcp040_odBoxOk 3
      ⟨1725, 1741, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_36 :
    pcp040_odBoxOk 3
      ⟨1741, 1757, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_37 :
    pcp040_odBoxOk 3
      ⟨1757, 1773, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_38 :
    pcp040_odBoxOk 3
      ⟨1773, 1789, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_39 :
    pcp040_odBoxOk 3
      ⟨1789, 1805, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_40 :
    pcp040_odBoxOk 3
      ⟨1805, 1821, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_41 :
    pcp040_odBoxOk 3
      ⟨1821, 1837, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_42 :
    pcp040_odBoxOk 3
      ⟨1837, 1853, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_43 :
    pcp040_odBoxOk 3
      ⟨1853, 1869, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_44 :
    pcp040_odBoxOk 3
      ⟨1869, 1885, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_45 :
    pcp040_odBoxOk 3
      ⟨1885, 1901, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_46 :
    pcp040_odBoxOk 3
      ⟨1901, 1917, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_47 :
    pcp040_odBoxOk 3
      ⟨1917, 1933, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_48 :
    pcp040_odBoxOk 3
      ⟨1933, 1949, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_49 :
    pcp040_odBoxOk 3
      ⟨1949, 1965, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_50 :
    pcp040_odBoxOk 3
      ⟨1965, 1981, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_51 :
    pcp040_odBoxOk 3
      ⟨1981, 1997, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_52 :
    pcp040_odBoxOk 3
      ⟨1997, 2013, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_53 :
    pcp040_odBoxOk 3
      ⟨2013, 2029, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_54 :
    pcp040_odBoxOk 3
      ⟨2029, 2045, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_55 :
    pcp040_odBoxOk 3
      ⟨2045, 2061, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_56 :
    pcp040_odBoxOk 3
      ⟨2061, 2077, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_57 :
    pcp040_odBoxOk 3
      ⟨2077, 2093, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_58 :
    pcp040_odBoxOk 3
      ⟨2093, 2109, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_59 :
    pcp040_odBoxOk 3
      ⟨2109, 2125, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_60 :
    pcp040_odBoxOk 3
      ⟨2125, 2141, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_61 :
    pcp040_odBoxOk 3
      ⟨2141, 2157, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_62 :
    pcp040_odBoxOk 3
      ⟨2157, 2173, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_63 :
    pcp040_odBoxOk 3
      ⟨2173, 2189, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_64 :
    pcp040_odBoxOk 3
      ⟨2189, 2205, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_65 :
    pcp040_odBoxOk 3
      ⟨2205, 2237, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_66 :
    pcp040_odBoxOk 3
      ⟨2237, 2269, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_67 :
    pcp040_odBoxOk 3
      ⟨2269, 2301, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_68 :
    pcp040_odBoxOk 3
      ⟨2301, 2333, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_69 :
    pcp040_odBoxOk 3
      ⟨2333, 2365, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_70 :
    pcp040_odBoxOk 3
      ⟨2365, 2397, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_71 :
    pcp040_odBoxOk 3
      ⟨2397, 2429, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_72 :
    pcp040_odBoxOk 3
      ⟨2429, 2461, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_73 :
    pcp040_odBoxOk 3
      ⟨2461, 2493, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_74 :
    pcp040_odBoxOk 3
      ⟨2493, 2525, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_75 :
    pcp040_odBoxOk 3
      ⟨2525, 2557, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_76 :
    pcp040_odBoxOk 3
      ⟨2557, 2589, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_77 :
    pcp040_odBoxOk 3
      ⟨2589, 2621, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_78 :
    pcp040_odBoxOk 3
      ⟨2621, 2653, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_79 :
    pcp040_odBoxOk 3
      ⟨2653, 2685, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_80 :
    pcp040_odBoxOk 3
      ⟨2685, 2749, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_81 :
    pcp040_odBoxOk 3
      ⟨2749, 2813, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_82 :
    pcp040_odBoxOk 3
      ⟨2813, 2877, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_83 :
    pcp040_odBoxOk 3
      ⟨2877, 2941, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_84 :
    pcp040_odBoxOk 3
      ⟨2941, 3005, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_85 :
    pcp040_odBoxOk 3
      ⟨3005, 3069, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_86 :
    pcp040_odBoxOk 3
      ⟨3069, 3133, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_87 :
    pcp040_odBoxOk 3
      ⟨3133, 3197, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_88 :
    pcp040_odBoxOk 3
      ⟨3197, 3261, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_89 :
    pcp040_odBoxOk 3
      ⟨3261, 3325, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_90 :
    pcp040_odBoxOk 3
      ⟨3325, 3389, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_91 :
    pcp040_odBoxOk 3
      ⟨3389, 3453, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_92 :
    pcp040_odBoxOk 3
      ⟨3453, 3517, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_93 :
    pcp040_odBoxOk 3
      ⟨3517, 3645, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_94 :
    pcp040_odBoxOk 3
      ⟨3645, 3773, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_95 :
    pcp040_odBoxOk 3
      ⟨3773, 3901, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_96 :
    pcp040_odBoxOk 3
      ⟨3901, 4029, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_97 :
    pcp040_odBoxOk 3
      ⟨4029, 4157, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_98 :
    pcp040_odBoxOk 3
      ⟨4157, 4285, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_99 :
    pcp040_odBoxOk 3
      ⟨4285, 4413, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_100 :
    pcp040_odBoxOk 3
      ⟨4413, 4541, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_101 :
    pcp040_odBoxOk 3
      ⟨4541, 4669, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_102 :
    pcp040_odBoxOk 3
      ⟨4669, 4797, 256, 30, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_103 :
    pcp040_odBoxOk 3
      ⟨4797, 4925, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_104 :
    pcp040_odBoxOk 3
      ⟨4925, 5053, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_105 :
    pcp040_odBoxOk 3
      ⟨5053, 5309, 256, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_106 :
    pcp040_odBoxOk 3
      ⟨5309, 5565, 256, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_107 :
    pcp040_odBoxOk 3
      ⟨5565, 5821, 256, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_108 :
    pcp040_odBoxOk 3
      ⟨5821, 6077, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_109 :
    pcp040_odBoxOk 3
      ⟨6077, 6333, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_110 :
    pcp040_odBoxOk 3
      ⟨6333, 6589, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_111 :
    pcp040_odBoxOk 3
      ⟨6589, 6845, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_112 :
    pcp040_odBoxOk 3
      ⟨6845, 7101, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_113 :
    pcp040_odBoxOk 3
      ⟨7101, 7357, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_114 :
    pcp040_odBoxOk 3
      ⟨7357, 7613, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_115 :
    pcp040_odBoxOk 3
      ⟨7613, 7869, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_116 :
    pcp040_odBoxOk 3
      ⟨7869, 8125, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_117 :
    pcp040_odBoxOk 3
      ⟨8125, 8381, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_118 :
    pcp040_odBoxOk 3
      ⟨8381, 8893, 256, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_119 :
    pcp040_odBoxOk 3
      ⟨8893, 9405, 256, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_120 :
    pcp040_odBoxOk 3
      ⟨9405, 9917, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_121 :
    pcp040_odBoxOk 3
      ⟨9917, 10429, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_122 :
    pcp040_odBoxOk 3
      ⟨10429, 10941, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_123 :
    pcp040_odBoxOk 3
      ⟨10941, 11453, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_124 :
    pcp040_odBoxOk 3
      ⟨22906, 23741, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od3_s1_125 :
    pcp040_odBoxOk 3
      ⟨23741, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp040_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨1267, 1269, 256, 44, 15, 1, false⟩, ⟨1269, 1273, 256, 44, 14, 1, false⟩,
   ⟨1273, 1277, 256, 44, 13, 1, false⟩, ⟨1277, 1285, 256, 44, 14, 2, false⟩,
   ⟨1285, 1293, 256, 43, 13, 1, false⟩, ⟨1293, 1301, 256, 43, 12, 1, false⟩,
   ⟨1301, 1309, 256, 43, 12, 1, false⟩, ⟨1309, 1317, 256, 43, 11, 1, false⟩,
   ⟨1317, 1325, 256, 43, 11, 1, false⟩, ⟨1325, 1333, 256, 43, 11, 1, false⟩,
   ⟨1333, 1341, 256, 43, 11, 1, false⟩, ⟨1341, 1357, 256, 43, 13, 1, false⟩,
   ⟨1357, 1373, 256, 43, 12, 1, false⟩, ⟨1373, 1389, 256, 43, 11, 1, false⟩,
   ⟨1389, 1405, 256, 43, 11, 1, false⟩, ⟨1405, 1421, 256, 43, 11, 1, false⟩,
   ⟨1421, 1437, 256, 43, 10, 1, false⟩, ⟨1437, 1453, 256, 43, 10, 1, false⟩,
   ⟨1453, 1469, 256, 43, 10, 1, false⟩, ⟨1469, 1485, 256, 43, 10, 1, false⟩,
   ⟨1485, 1501, 256, 43, 10, 1, false⟩, ⟨1501, 1517, 256, 43, 10, 1, false⟩,
   ⟨1517, 1533, 256, 43, 10, 1, false⟩, ⟨1533, 1549, 256, 43, 10, 1, false⟩,
   ⟨1549, 1565, 256, 42, 9, 1, false⟩, ⟨1565, 1581, 256, 42, 9, 1, false⟩,
   ⟨1581, 1597, 256, 42, 9, 1, false⟩, ⟨1597, 1613, 256, 42, 9, 1, false⟩,
   ⟨1613, 1629, 256, 42, 9, 1, false⟩, ⟨1629, 1645, 256, 42, 9, 1, false⟩,
   ⟨1645, 1661, 256, 42, 9, 1, false⟩, ⟨1661, 1677, 256, 42, 9, 1, false⟩,
   ⟨1677, 1693, 256, 42, 9, 1, false⟩, ⟨1693, 1709, 256, 42, 9, 1, false⟩,
   ⟨1709, 1725, 256, 42, 9, 1, false⟩, ⟨1725, 1741, 256, 42, 9, 1, false⟩,
   ⟨1741, 1757, 256, 42, 9, 1, false⟩, ⟨1757, 1773, 256, 42, 9, 1, false⟩,
   ⟨1773, 1789, 256, 42, 9, 1, false⟩, ⟨1789, 1805, 256, 42, 9, 1, false⟩,
   ⟨1805, 1821, 256, 41, 9, 1, false⟩, ⟨1821, 1837, 256, 41, 9, 1, false⟩,
   ⟨1837, 1853, 256, 41, 9, 1, false⟩, ⟨1853, 1869, 256, 41, 9, 1, false⟩,
   ⟨1869, 1885, 256, 41, 9, 1, false⟩, ⟨1885, 1901, 256, 41, 9, 1, false⟩,
   ⟨1901, 1917, 256, 41, 9, 1, false⟩, ⟨1917, 1933, 256, 41, 9, 1, false⟩,
   ⟨1933, 1949, 256, 41, 9, 1, false⟩, ⟨1949, 1965, 256, 41, 9, 1, false⟩,
   ⟨1965, 1981, 256, 41, 9, 1, false⟩, ⟨1981, 1997, 256, 41, 9, 1, false⟩,
   ⟨1997, 2013, 256, 41, 9, 1, false⟩, ⟨2013, 2029, 256, 41, 9, 1, false⟩,
   ⟨2029, 2045, 256, 41, 9, 1, false⟩, ⟨2045, 2061, 256, 41, 9, 1, false⟩,
   ⟨2061, 2077, 256, 40, 8, 1, false⟩, ⟨2077, 2093, 256, 40, 8, 1, false⟩,
   ⟨2093, 2109, 256, 40, 8, 1, false⟩, ⟨2109, 2125, 256, 40, 8, 1, false⟩]
def pcp040_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨2125, 2141, 256, 40, 8, 1, false⟩, ⟨2141, 2157, 256, 40, 8, 1, false⟩,
   ⟨2157, 2173, 256, 40, 8, 1, false⟩, ⟨2173, 2189, 256, 40, 8, 1, false⟩,
   ⟨2189, 2205, 256, 40, 8, 1, false⟩, ⟨2205, 2237, 256, 40, 11, 1, false⟩,
   ⟨2237, 2269, 256, 40, 9, 1, false⟩, ⟨2269, 2301, 256, 40, 9, 1, false⟩,
   ⟨2301, 2333, 256, 40, 8, 1, false⟩, ⟨2333, 2365, 256, 39, 8, 1, false⟩,
   ⟨2365, 2397, 256, 39, 8, 1, false⟩, ⟨2397, 2429, 256, 39, 7, 1, false⟩,
   ⟨2429, 2461, 256, 39, 7, 1, false⟩, ⟨2461, 2493, 256, 39, 7, 1, false⟩,
   ⟨2493, 2525, 256, 39, 7, 1, false⟩, ⟨2525, 2557, 256, 39, 7, 1, false⟩,
   ⟨2557, 2589, 256, 39, 7, 1, false⟩, ⟨2589, 2621, 256, 38, 6, 1, false⟩,
   ⟨2621, 2653, 256, 38, 6, 1, false⟩, ⟨2653, 2685, 256, 38, 6, 1, false⟩,
   ⟨2685, 2749, 256, 38, 9, 1, false⟩, ⟨2749, 2813, 256, 38, 7, 1, false⟩,
   ⟨2813, 2877, 256, 38, 7, 1, false⟩, ⟨2877, 2941, 256, 37, 7, 1, false⟩,
   ⟨2941, 3005, 256, 37, 6, 1, false⟩, ⟨3005, 3069, 256, 37, 6, 1, false⟩,
   ⟨3069, 3133, 256, 37, 6, 1, false⟩, ⟨3133, 3197, 256, 36, 6, 1, false⟩,
   ⟨3197, 3261, 256, 36, 5, 1, false⟩, ⟨3261, 3325, 256, 36, 5, 1, false⟩,
   ⟨3325, 3389, 256, 36, 5, 1, false⟩, ⟨3389, 3453, 256, 35, 5, 1, false⟩,
   ⟨3453, 3517, 256, 35, 5, 1, false⟩, ⟨3517, 3645, 256, 35, 8, 1, false⟩,
   ⟨3645, 3773, 256, 34, 6, 1, false⟩, ⟨3773, 3901, 256, 34, 6, 1, false⟩,
   ⟨3901, 4029, 256, 33, 6, 1, false⟩, ⟨4029, 4157, 256, 33, 5, 1, false⟩,
   ⟨4157, 4285, 256, 32, 5, 1, false⟩, ⟨4285, 4413, 256, 32, 5, 1, false⟩,
   ⟨4413, 4541, 256, 31, 5, 1, false⟩, ⟨4541, 4669, 256, 31, 5, 1, false⟩,
   ⟨4669, 4797, 256, 30, 9, 0, false⟩, ⟨4797, 4925, 256, 30, 6, 0, false⟩,
   ⟨4925, 5053, 256, 29, 5, 0, false⟩, ⟨5053, 5309, 256, 29, 7, 1, false⟩,
   ⟨5309, 5565, 256, 28, 6, 1, false⟩, ⟨5565, 5821, 256, 27, 6, 1, false⟩,
   ⟨5821, 6077, 256, 26, 6, 0, false⟩, ⟨6077, 6333, 256, 25, 5, 0, false⟩,
   ⟨6333, 6589, 256, 24, 5, 0, false⟩, ⟨6589, 6845, 256, 23, 5, 0, false⟩,
   ⟨6845, 7101, 256, 22, 5, 0, false⟩, ⟨7101, 7357, 256, 21, 4, 0, false⟩,
   ⟨7357, 7613, 256, 20, 4, 0, false⟩, ⟨7613, 7869, 256, 19, 4, 0, false⟩,
   ⟨7869, 8125, 256, 18, 4, 0, false⟩, ⟨8125, 8381, 256, 17, 4, 0, false⟩,
   ⟨8381, 8893, 256, 16, 6, 1, false⟩, ⟨8893, 9405, 256, 14, 6, 0, false⟩]
def pcp040_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨9405, 9917, 256, 12, 5, 0, false⟩, ⟨9917, 10429, 256, 10, 5, 0, false⟩,
   ⟨10429, 10941, 256, 8, 5, 0, false⟩, ⟨10941, 11453, 256, 6, 4, 0, false⟩,
   ⟨22906, 23741, 512, 4, 4, 0, false⟩, ⟨23741, 24576, 512, 2, 2, 0, false⟩]
def pcp040_od3_s1_boxes : List OddFastBox :=
  pcp040_od3_s1_boxes_c0 ++ pcp040_od3_s1_boxes_c1 ++ pcp040_od3_s1_boxes_c2
private theorem pcp040_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 3 48 1 24576 512
      2125 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 3 48 1 24576 512
      1267 256 (pcp040_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_59 <|
  hr
private theorem pcp040_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 3 48 1 24576 512
      9405 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 3 48 1 24576 512
      2125 256 (pcp040_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_119 <|
  hr
private theorem pcp040_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 3 48 1 24576 512
      9405 256 pcp040_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od3_s1_125 <|
  checkOddSegFast_nil (by decide)
theorem pcp040_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 3 48 1 24576 512
      1267 256 pcp040_od3_s1_boxes = true :=
  pcp040_od3_s1_ok_s0 <|
  pcp040_od3_s1_ok_s1 <|
  pcp040_od3_s1_ok_last

theorem pcp040_od3_s1 :
    OnRect 1027 1030 2525 2545 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 3
        1267 256 24576 512) :=
  pcp040_oddSeg 3 1267 256 (by decide) 24576 512 (by decide)
    pcp040_od3_s1_boxes rfl pcp040_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
