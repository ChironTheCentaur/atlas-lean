/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP018Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[2113/1600,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp018_od2_s0_0 :
    pcp018_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od2_s0_1 :
    pcp018_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od2_s0_2 :
    pcp018_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od2_s0_3 :
    pcp018_odBoxOk 2
      ⟨102, 103, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od2_s0_4 :
    pcp018_odBoxOk 2
      ⟨103, 104, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od2_s0_5 :
    pcp018_odBoxOk 2
      ⟨208, 209, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od2_s0_6 :
    pcp018_odBoxOk 2
      ⟨418, 419, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od2_s0_7 :
    pcp018_odBoxOk 2
      ⟨838, 839, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp018_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 12, 1, true⟩,
   ⟨102, 103, 32, 45, 12, 1, true⟩, ⟨103, 104, 32, 45, 13, 1, true⟩,
   ⟨208, 209, 64, 45, 13, 1, true⟩, ⟨418, 419, 128, 45, 15, 1, true⟩,
   ⟨838, 839, 256, 51, 15, 4, true⟩]
theorem pcp018_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 2 48 1 839 256 48 16 pcp018_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od2_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 2
        48 16 839 256) :=
  pcp018_oddSeg 2 48 16 (by decide) 839 256 (by decide)
    pcp018_od2_s0_boxes rfl pcp018_od2_s0_ok

theorem pcp018_od2_s1_0 :
    pcp018_odBoxOk 2
      ⟨1335, 1337, 256, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_1 :
    pcp018_odBoxOk 2
      ⟨1337, 1341, 256, 43, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_2 :
    pcp018_odBoxOk 2
      ⟨1341, 1345, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_3 :
    pcp018_odBoxOk 2
      ⟨1345, 1349, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_4 :
    pcp018_odBoxOk 2
      ⟨1349, 1357, 256, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_5 :
    pcp018_odBoxOk 2
      ⟨1357, 1365, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_6 :
    pcp018_odBoxOk 2
      ⟨1365, 1373, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_7 :
    pcp018_odBoxOk 2
      ⟨1373, 1381, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_8 :
    pcp018_odBoxOk 2
      ⟨1381, 1389, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_9 :
    pcp018_odBoxOk 2
      ⟨1389, 1397, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_10 :
    pcp018_odBoxOk 2
      ⟨1397, 1405, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_11 :
    pcp018_odBoxOk 2
      ⟨1405, 1413, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_12 :
    pcp018_odBoxOk 2
      ⟨1413, 1421, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_13 :
    pcp018_odBoxOk 2
      ⟨1421, 1429, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_14 :
    pcp018_odBoxOk 2
      ⟨1429, 1437, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_15 :
    pcp018_odBoxOk 2
      ⟨1437, 1445, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_16 :
    pcp018_odBoxOk 2
      ⟨1445, 1453, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_17 :
    pcp018_odBoxOk 2
      ⟨1453, 1469, 256, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_18 :
    pcp018_odBoxOk 2
      ⟨1469, 1485, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_19 :
    pcp018_odBoxOk 2
      ⟨1485, 1501, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_20 :
    pcp018_odBoxOk 2
      ⟨1501, 1517, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_21 :
    pcp018_odBoxOk 2
      ⟨1517, 1533, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_22 :
    pcp018_odBoxOk 2
      ⟨1533, 1549, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_23 :
    pcp018_odBoxOk 2
      ⟨1549, 1565, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_24 :
    pcp018_odBoxOk 2
      ⟨1565, 1581, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_25 :
    pcp018_odBoxOk 2
      ⟨1581, 1597, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_26 :
    pcp018_odBoxOk 2
      ⟨1597, 1613, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_27 :
    pcp018_odBoxOk 2
      ⟨1613, 1629, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_28 :
    pcp018_odBoxOk 2
      ⟨1629, 1645, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_29 :
    pcp018_odBoxOk 2
      ⟨1645, 1661, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_30 :
    pcp018_odBoxOk 2
      ⟨1661, 1677, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_31 :
    pcp018_odBoxOk 2
      ⟨1677, 1693, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_32 :
    pcp018_odBoxOk 2
      ⟨1693, 1709, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_33 :
    pcp018_odBoxOk 2
      ⟨1709, 1725, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_34 :
    pcp018_odBoxOk 2
      ⟨1725, 1741, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_35 :
    pcp018_odBoxOk 2
      ⟨1741, 1757, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_36 :
    pcp018_odBoxOk 2
      ⟨1757, 1773, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_37 :
    pcp018_odBoxOk 2
      ⟨1773, 1789, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_38 :
    pcp018_odBoxOk 2
      ⟨1789, 1805, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_39 :
    pcp018_odBoxOk 2
      ⟨1805, 1821, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_40 :
    pcp018_odBoxOk 2
      ⟨1821, 1837, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_41 :
    pcp018_odBoxOk 2
      ⟨1837, 1853, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_42 :
    pcp018_odBoxOk 2
      ⟨1853, 1869, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_43 :
    pcp018_odBoxOk 2
      ⟨1869, 1885, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_44 :
    pcp018_odBoxOk 2
      ⟨1885, 1901, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_45 :
    pcp018_odBoxOk 2
      ⟨1901, 1917, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_46 :
    pcp018_odBoxOk 2
      ⟨1917, 1933, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_47 :
    pcp018_odBoxOk 2
      ⟨1933, 1949, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_48 :
    pcp018_odBoxOk 2
      ⟨1949, 1965, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_49 :
    pcp018_odBoxOk 2
      ⟨1965, 1981, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_50 :
    pcp018_odBoxOk 2
      ⟨1981, 1997, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_51 :
    pcp018_odBoxOk 2
      ⟨1997, 2013, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_52 :
    pcp018_odBoxOk 2
      ⟨2013, 2029, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_53 :
    pcp018_odBoxOk 2
      ⟨2029, 2045, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_54 :
    pcp018_odBoxOk 2
      ⟨2045, 2061, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_55 :
    pcp018_odBoxOk 2
      ⟨2061, 2077, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_56 :
    pcp018_odBoxOk 2
      ⟨2077, 2093, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_57 :
    pcp018_odBoxOk 2
      ⟨2093, 2109, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_58 :
    pcp018_odBoxOk 2
      ⟨2109, 2125, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_59 :
    pcp018_odBoxOk 2
      ⟨2125, 2141, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_60 :
    pcp018_odBoxOk 2
      ⟨2141, 2157, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_61 :
    pcp018_odBoxOk 2
      ⟨2157, 2173, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_62 :
    pcp018_odBoxOk 2
      ⟨2173, 2189, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_63 :
    pcp018_odBoxOk 2
      ⟨2189, 2205, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_64 :
    pcp018_odBoxOk 2
      ⟨2205, 2221, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_65 :
    pcp018_odBoxOk 2
      ⟨2221, 2237, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_66 :
    pcp018_odBoxOk 2
      ⟨2237, 2253, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_67 :
    pcp018_odBoxOk 2
      ⟨2253, 2269, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_68 :
    pcp018_odBoxOk 2
      ⟨2269, 2285, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_69 :
    pcp018_odBoxOk 2
      ⟨2285, 2317, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_70 :
    pcp018_odBoxOk 2
      ⟨2317, 2349, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_71 :
    pcp018_odBoxOk 2
      ⟨2349, 2381, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_72 :
    pcp018_odBoxOk 2
      ⟨2381, 2413, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_73 :
    pcp018_odBoxOk 2
      ⟨2413, 2445, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_74 :
    pcp018_odBoxOk 2
      ⟨2445, 2477, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_75 :
    pcp018_odBoxOk 2
      ⟨2477, 2509, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_76 :
    pcp018_odBoxOk 2
      ⟨2509, 2541, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_77 :
    pcp018_odBoxOk 2
      ⟨2541, 2573, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_78 :
    pcp018_odBoxOk 2
      ⟨2573, 2605, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_79 :
    pcp018_odBoxOk 2
      ⟨2605, 2637, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_80 :
    pcp018_odBoxOk 2
      ⟨2637, 2669, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_81 :
    pcp018_odBoxOk 2
      ⟨2669, 2701, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_82 :
    pcp018_odBoxOk 2
      ⟨2701, 2733, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_83 :
    pcp018_odBoxOk 2
      ⟨2733, 2765, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_84 :
    pcp018_odBoxOk 2
      ⟨2765, 2797, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_85 :
    pcp018_odBoxOk 2
      ⟨2797, 2829, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_86 :
    pcp018_odBoxOk 2
      ⟨2829, 2861, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_87 :
    pcp018_odBoxOk 2
      ⟨2861, 2893, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_88 :
    pcp018_odBoxOk 2
      ⟨2893, 2925, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_89 :
    pcp018_odBoxOk 2
      ⟨2925, 2957, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_90 :
    pcp018_odBoxOk 2
      ⟨2957, 3021, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_91 :
    pcp018_odBoxOk 2
      ⟨3021, 3085, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_92 :
    pcp018_odBoxOk 2
      ⟨3085, 3149, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_93 :
    pcp018_odBoxOk 2
      ⟨3149, 3213, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_94 :
    pcp018_odBoxOk 2
      ⟨3213, 3277, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_95 :
    pcp018_odBoxOk 2
      ⟨3277, 3341, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_96 :
    pcp018_odBoxOk 2
      ⟨3341, 3405, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_97 :
    pcp018_odBoxOk 2
      ⟨3405, 3469, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_98 :
    pcp018_odBoxOk 2
      ⟨3469, 3533, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_99 :
    pcp018_odBoxOk 2
      ⟨3533, 3597, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_100 :
    pcp018_odBoxOk 2
      ⟨3597, 3661, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_101 :
    pcp018_odBoxOk 2
      ⟨3661, 3725, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_102 :
    pcp018_odBoxOk 2
      ⟨3725, 3789, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_103 :
    pcp018_odBoxOk 2
      ⟨3789, 3853, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_104 :
    pcp018_odBoxOk 2
      ⟨3853, 3917, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_105 :
    pcp018_odBoxOk 2
      ⟨3917, 3981, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_106 :
    pcp018_odBoxOk 2
      ⟨3981, 4045, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_107 :
    pcp018_odBoxOk 2
      ⟨4045, 4173, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_108 :
    pcp018_odBoxOk 2
      ⟨4173, 4301, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_109 :
    pcp018_odBoxOk 2
      ⟨4301, 4429, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_110 :
    pcp018_odBoxOk 2
      ⟨4429, 4557, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_111 :
    pcp018_odBoxOk 2
      ⟨4557, 4685, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_112 :
    pcp018_odBoxOk 2
      ⟨4685, 4813, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_113 :
    pcp018_odBoxOk 2
      ⟨4813, 4941, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_114 :
    pcp018_odBoxOk 2
      ⟨4941, 5069, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_115 :
    pcp018_odBoxOk 2
      ⟨5069, 5197, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_116 :
    pcp018_odBoxOk 2
      ⟨5197, 5325, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_117 :
    pcp018_odBoxOk 2
      ⟨5325, 5453, 256, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_118 :
    pcp018_odBoxOk 2
      ⟨5453, 5581, 256, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_119 :
    pcp018_odBoxOk 2
      ⟨5581, 5709, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_120 :
    pcp018_odBoxOk 2
      ⟨5709, 5837, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_121 :
    pcp018_odBoxOk 2
      ⟨5837, 5965, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_122 :
    pcp018_odBoxOk 2
      ⟨5965, 6221, 256, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_123 :
    pcp018_odBoxOk 2
      ⟨6221, 6477, 256, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_124 :
    pcp018_odBoxOk 2
      ⟨6477, 6733, 256, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_125 :
    pcp018_odBoxOk 2
      ⟨6733, 6989, 256, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_126 :
    pcp018_odBoxOk 2
      ⟨6989, 7245, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_127 :
    pcp018_odBoxOk 2
      ⟨7245, 7501, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_128 :
    pcp018_odBoxOk 2
      ⟨7501, 7757, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_129 :
    pcp018_odBoxOk 2
      ⟨7757, 8013, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_130 :
    pcp018_odBoxOk 2
      ⟨8013, 8269, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_131 :
    pcp018_odBoxOk 2
      ⟨8269, 8525, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_132 :
    pcp018_odBoxOk 2
      ⟨8525, 8781, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_133 :
    pcp018_odBoxOk 2
      ⟨8781, 9037, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_134 :
    pcp018_odBoxOk 2
      ⟨9037, 9293, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_135 :
    pcp018_odBoxOk 2
      ⟨9293, 9549, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_136 :
    pcp018_odBoxOk 2
      ⟨9549, 9805, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_137 :
    pcp018_odBoxOk 2
      ⟨9805, 10317, 256, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_138 :
    pcp018_odBoxOk 2
      ⟨10317, 10829, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_139 :
    pcp018_odBoxOk 2
      ⟨10829, 11341, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_140 :
    pcp018_odBoxOk 2
      ⟨22682, 23629, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od2_s1_141 :
    pcp018_odBoxOk 2
      ⟨23629, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨1335, 1337, 256, 43, 15, 2, false⟩, ⟨1337, 1341, 256, 43, 14, 2, false⟩,
   ⟨1341, 1345, 256, 43, 13, 1, false⟩, ⟨1345, 1349, 256, 43, 12, 1, false⟩,
   ⟨1349, 1357, 256, 43, 15, 2, false⟩, ⟨1357, 1365, 256, 43, 13, 1, false⟩,
   ⟨1365, 1373, 256, 43, 12, 1, false⟩, ⟨1373, 1381, 256, 43, 11, 1, false⟩,
   ⟨1381, 1389, 256, 43, 11, 1, false⟩, ⟨1389, 1397, 256, 43, 11, 1, false⟩,
   ⟨1397, 1405, 256, 43, 11, 1, false⟩, ⟨1405, 1413, 256, 43, 11, 1, false⟩,
   ⟨1413, 1421, 256, 43, 10, 1, false⟩, ⟨1421, 1429, 256, 43, 10, 1, false⟩,
   ⟨1429, 1437, 256, 43, 10, 1, false⟩, ⟨1437, 1445, 256, 43, 10, 1, false⟩,
   ⟨1445, 1453, 256, 43, 10, 1, false⟩, ⟨1453, 1469, 256, 43, 13, 2, false⟩,
   ⟨1469, 1485, 256, 43, 12, 1, false⟩, ⟨1485, 1501, 256, 43, 11, 1, false⟩,
   ⟨1501, 1517, 256, 43, 11, 1, false⟩, ⟨1517, 1533, 256, 43, 11, 1, false⟩,
   ⟨1533, 1549, 256, 43, 10, 1, false⟩, ⟨1549, 1565, 256, 42, 10, 1, false⟩,
   ⟨1565, 1581, 256, 42, 10, 1, false⟩, ⟨1581, 1597, 256, 42, 9, 1, false⟩,
   ⟨1597, 1613, 256, 42, 9, 1, false⟩, ⟨1613, 1629, 256, 42, 9, 1, false⟩,
   ⟨1629, 1645, 256, 42, 9, 1, false⟩, ⟨1645, 1661, 256, 42, 9, 1, false⟩,
   ⟨1661, 1677, 256, 42, 9, 1, false⟩, ⟨1677, 1693, 256, 42, 9, 1, false⟩,
   ⟨1693, 1709, 256, 42, 9, 1, false⟩, ⟨1709, 1725, 256, 42, 9, 1, false⟩,
   ⟨1725, 1741, 256, 42, 9, 1, false⟩, ⟨1741, 1757, 256, 42, 9, 1, false⟩,
   ⟨1757, 1773, 256, 42, 9, 1, false⟩, ⟨1773, 1789, 256, 42, 9, 1, false⟩,
   ⟨1789, 1805, 256, 42, 9, 1, false⟩, ⟨1805, 1821, 256, 41, 9, 1, false⟩,
   ⟨1821, 1837, 256, 41, 9, 1, false⟩, ⟨1837, 1853, 256, 41, 9, 1, false⟩,
   ⟨1853, 1869, 256, 41, 9, 1, false⟩, ⟨1869, 1885, 256, 41, 9, 1, false⟩,
   ⟨1885, 1901, 256, 41, 9, 1, false⟩, ⟨1901, 1917, 256, 41, 9, 1, false⟩,
   ⟨1917, 1933, 256, 41, 8, 1, false⟩, ⟨1933, 1949, 256, 41, 8, 1, false⟩,
   ⟨1949, 1965, 256, 41, 8, 1, false⟩, ⟨1965, 1981, 256, 41, 8, 1, false⟩,
   ⟨1981, 1997, 256, 41, 8, 1, false⟩, ⟨1997, 2013, 256, 41, 8, 1, false⟩,
   ⟨2013, 2029, 256, 41, 8, 1, false⟩, ⟨2029, 2045, 256, 41, 8, 1, false⟩,
   ⟨2045, 2061, 256, 41, 7, 1, false⟩, ⟨2061, 2077, 256, 40, 7, 1, false⟩,
   ⟨2077, 2093, 256, 40, 7, 1, false⟩, ⟨2093, 2109, 256, 40, 7, 1, false⟩,
   ⟨2109, 2125, 256, 40, 7, 1, false⟩, ⟨2125, 2141, 256, 40, 7, 1, false⟩]
def pcp018_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨2141, 2157, 256, 40, 7, 1, false⟩, ⟨2157, 2173, 256, 40, 7, 1, false⟩,
   ⟨2173, 2189, 256, 40, 7, 1, false⟩, ⟨2189, 2205, 256, 40, 7, 1, false⟩,
   ⟨2205, 2221, 256, 40, 7, 1, false⟩, ⟨2221, 2237, 256, 40, 7, 1, false⟩,
   ⟨2237, 2253, 256, 40, 7, 1, false⟩, ⟨2253, 2269, 256, 40, 7, 1, false⟩,
   ⟨2269, 2285, 256, 40, 7, 1, false⟩, ⟨2285, 2317, 256, 40, 11, 1, false⟩,
   ⟨2317, 2349, 256, 39, 9, 1, false⟩, ⟨2349, 2381, 256, 39, 9, 1, false⟩,
   ⟨2381, 2413, 256, 39, 8, 1, false⟩, ⟨2413, 2445, 256, 39, 7, 1, false⟩,
   ⟨2445, 2477, 256, 39, 7, 1, false⟩, ⟨2477, 2509, 256, 39, 7, 1, false⟩,
   ⟨2509, 2541, 256, 39, 7, 1, false⟩, ⟨2541, 2573, 256, 39, 7, 1, false⟩,
   ⟨2573, 2605, 256, 38, 7, 1, false⟩, ⟨2605, 2637, 256, 38, 7, 1, false⟩,
   ⟨2637, 2669, 256, 38, 7, 1, false⟩, ⟨2669, 2701, 256, 38, 7, 1, false⟩,
   ⟨2701, 2733, 256, 38, 7, 1, false⟩, ⟨2733, 2765, 256, 38, 6, 1, false⟩,
   ⟨2765, 2797, 256, 38, 6, 1, false⟩, ⟨2797, 2829, 256, 38, 5, 1, false⟩,
   ⟨2829, 2861, 256, 37, 5, 1, false⟩, ⟨2861, 2893, 256, 37, 5, 1, false⟩,
   ⟨2893, 2925, 256, 37, 5, 1, false⟩, ⟨2925, 2957, 256, 37, 5, 1, false⟩,
   ⟨2957, 3021, 256, 37, 9, 1, false⟩, ⟨3021, 3085, 256, 37, 7, 1, false⟩,
   ⟨3085, 3149, 256, 36, 7, 1, false⟩, ⟨3149, 3213, 256, 36, 7, 1, false⟩,
   ⟨3213, 3277, 256, 36, 6, 1, false⟩, ⟨3277, 3341, 256, 36, 5, 1, false⟩,
   ⟨3341, 3405, 256, 35, 5, 1, false⟩, ⟨3405, 3469, 256, 35, 5, 1, false⟩,
   ⟨3469, 3533, 256, 35, 5, 1, false⟩, ⟨3533, 3597, 256, 35, 5, 1, false⟩,
   ⟨3597, 3661, 256, 34, 5, 1, false⟩, ⟨3661, 3725, 256, 34, 5, 1, false⟩,
   ⟨3725, 3789, 256, 34, 5, 1, false⟩, ⟨3789, 3853, 256, 34, 5, 1, false⟩,
   ⟨3853, 3917, 256, 33, 5, 1, false⟩, ⟨3917, 3981, 256, 33, 5, 1, false⟩,
   ⟨3981, 4045, 256, 33, 5, 1, false⟩, ⟨4045, 4173, 256, 33, 7, 1, false⟩,
   ⟨4173, 4301, 256, 32, 6, 1, false⟩, ⟨4301, 4429, 256, 32, 5, 1, false⟩,
   ⟨4429, 4557, 256, 31, 5, 1, false⟩, ⟨4557, 4685, 256, 31, 5, 1, false⟩,
   ⟨4685, 4813, 256, 30, 5, 1, false⟩, ⟨4813, 4941, 256, 30, 5, 1, false⟩,
   ⟨4941, 5069, 256, 29, 5, 1, false⟩, ⟨5069, 5197, 256, 29, 5, 1, false⟩,
   ⟨5197, 5325, 256, 28, 5, 1, false⟩, ⟨5325, 5453, 256, 28, 4, 1, false⟩,
   ⟨5453, 5581, 256, 27, 4, 1, false⟩, ⟨5581, 5709, 256, 27, 6, 0, false⟩]
def pcp018_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨5709, 5837, 256, 26, 5, 0, false⟩, ⟨5837, 5965, 256, 26, 5, 0, false⟩,
   ⟨5965, 6221, 256, 25, 7, 1, false⟩, ⟨6221, 6477, 256, 24, 5, 1, false⟩,
   ⟨6477, 6733, 256, 23, 5, 1, false⟩, ⟨6733, 6989, 256, 22, 7, 0, false⟩,
   ⟨6989, 7245, 256, 21, 5, 0, false⟩, ⟨7245, 7501, 256, 20, 5, 0, false⟩,
   ⟨7501, 7757, 256, 19, 5, 0, false⟩, ⟨7757, 8013, 256, 18, 5, 0, false⟩,
   ⟨8013, 8269, 256, 17, 5, 0, false⟩, ⟨8269, 8525, 256, 16, 4, 0, false⟩,
   ⟨8525, 8781, 256, 15, 4, 0, false⟩, ⟨8781, 9037, 256, 14, 4, 0, false⟩,
   ⟨9037, 9293, 256, 13, 4, 0, false⟩, ⟨9293, 9549, 256, 12, 4, 0, false⟩,
   ⟨9549, 9805, 256, 11, 4, 0, false⟩, ⟨9805, 10317, 256, 10, 6, 1, false⟩,
   ⟨10317, 10829, 256, 8, 5, 0, false⟩, ⟨10829, 11341, 256, 6, 5, 0, false⟩,
   ⟨22682, 23629, 512, 4, 3, 0, false⟩, ⟨23629, 24576, 512, 2, 2, 0, false⟩]
def pcp018_od2_s1_boxes : List OddFastBox :=
  pcp018_od2_s1_boxes_c0 ++ pcp018_od2_s1_boxes_c1 ++ pcp018_od2_s1_boxes_c2
private theorem pcp018_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 2 48 1 24576 512
      2141 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 2 48 1 24576 512
      1335 256 (pcp018_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_59 <|
  hr
private theorem pcp018_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 2 48 1 24576 512
      5709 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 2 48 1 24576 512
      2141 256 (pcp018_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_119 <|
  hr
private theorem pcp018_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 2 48 1 24576 512
      5709 256 pcp018_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od2_s1_141 <|
  checkOddSegFast_nil (by decide)
theorem pcp018_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 2 48 1 24576 512
      1335 256 pcp018_od2_s1_boxes = true :=
  pcp018_od2_s1_ok_s0 <|
  pcp018_od2_s1_ok_s1 <|
  pcp018_od2_s1_ok_last

theorem pcp018_od2_s1 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 2
        1335 256 24576 512) :=
  pcp018_oddSeg 2 1335 256 (by decide) 24576 512 (by decide)
    pcp018_od2_s1_boxes rfl pcp018_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
