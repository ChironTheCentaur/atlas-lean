/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP001Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[32/25,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp001_od2_s0_0 :
    pcp001_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od2_s0_1 :
    pcp001_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od2_s0_2 :
    pcp001_odBoxOk 2
      ⟨50, 51, 16, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od2_s0_3 :
    pcp001_odBoxOk 2
      ⟨102, 103, 32, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od2_s0_4 :
    pcp001_odBoxOk 2
      ⟨412, 413, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
def pcp001_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 16, 1, true⟩,
   ⟨102, 103, 32, 45, 16, 1, true⟩, ⟨412, 413, 128, 45, 15, 4, true⟩]
theorem pcp001_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 2 48 1 413 128 48 16 pcp001_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od2_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 2
        48 16 413 128) :=
  pcp001_oddSeg 2 48 16 (by decide) 413 128 (by decide)
    pcp001_od2_s0_boxes rfl pcp001_od2_s0_ok

theorem pcp001_od2_s1_0 :
    pcp001_odBoxOk 2
      ⟨1382, 1383, 256, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_1 :
    pcp001_odBoxOk 2
      ⟨1383, 1385, 256, 43, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_2 :
    pcp001_odBoxOk 2
      ⟨1385, 1389, 256, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_3 :
    pcp001_odBoxOk 2
      ⟨1389, 1393, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_4 :
    pcp001_odBoxOk 2
      ⟨1393, 1397, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_5 :
    pcp001_odBoxOk 2
      ⟨1397, 1405, 256, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_6 :
    pcp001_odBoxOk 2
      ⟨1405, 1413, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_7 :
    pcp001_odBoxOk 2
      ⟨1413, 1421, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_8 :
    pcp001_odBoxOk 2
      ⟨1421, 1429, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_9 :
    pcp001_odBoxOk 2
      ⟨1429, 1437, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_10 :
    pcp001_odBoxOk 2
      ⟨1437, 1445, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_11 :
    pcp001_odBoxOk 2
      ⟨1445, 1453, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_12 :
    pcp001_odBoxOk 2
      ⟨1453, 1461, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_13 :
    pcp001_odBoxOk 2
      ⟨1461, 1469, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_14 :
    pcp001_odBoxOk 2
      ⟨1469, 1477, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_15 :
    pcp001_odBoxOk 2
      ⟨1477, 1485, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_16 :
    pcp001_odBoxOk 2
      ⟨1485, 1493, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_17 :
    pcp001_odBoxOk 2
      ⟨1493, 1509, 256, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_18 :
    pcp001_odBoxOk 2
      ⟨1509, 1525, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_19 :
    pcp001_odBoxOk 2
      ⟨1525, 1541, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_20 :
    pcp001_odBoxOk 2
      ⟨1541, 1557, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_21 :
    pcp001_odBoxOk 2
      ⟨1557, 1573, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_22 :
    pcp001_odBoxOk 2
      ⟨1573, 1589, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_23 :
    pcp001_odBoxOk 2
      ⟨1589, 1605, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_24 :
    pcp001_odBoxOk 2
      ⟨1605, 1621, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_25 :
    pcp001_odBoxOk 2
      ⟨1621, 1637, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_26 :
    pcp001_odBoxOk 2
      ⟨1637, 1653, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_27 :
    pcp001_odBoxOk 2
      ⟨1653, 1669, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_28 :
    pcp001_odBoxOk 2
      ⟨1669, 1685, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_29 :
    pcp001_odBoxOk 2
      ⟨1685, 1701, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_30 :
    pcp001_odBoxOk 2
      ⟨1701, 1717, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_31 :
    pcp001_odBoxOk 2
      ⟨1717, 1733, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_32 :
    pcp001_odBoxOk 2
      ⟨1733, 1749, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_33 :
    pcp001_odBoxOk 2
      ⟨1749, 1765, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_34 :
    pcp001_odBoxOk 2
      ⟨1765, 1781, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_35 :
    pcp001_odBoxOk 2
      ⟨1781, 1797, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_36 :
    pcp001_odBoxOk 2
      ⟨1797, 1813, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_37 :
    pcp001_odBoxOk 2
      ⟨1813, 1829, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_38 :
    pcp001_odBoxOk 2
      ⟨1829, 1845, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_39 :
    pcp001_odBoxOk 2
      ⟨1845, 1861, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_40 :
    pcp001_odBoxOk 2
      ⟨1861, 1877, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_41 :
    pcp001_odBoxOk 2
      ⟨1877, 1893, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_42 :
    pcp001_odBoxOk 2
      ⟨1893, 1909, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_43 :
    pcp001_odBoxOk 2
      ⟨1909, 1925, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_44 :
    pcp001_odBoxOk 2
      ⟨1925, 1941, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_45 :
    pcp001_odBoxOk 2
      ⟨1941, 1957, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_46 :
    pcp001_odBoxOk 2
      ⟨1957, 1973, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_47 :
    pcp001_odBoxOk 2
      ⟨1973, 1989, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_48 :
    pcp001_odBoxOk 2
      ⟨1989, 2005, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_49 :
    pcp001_odBoxOk 2
      ⟨2005, 2021, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_50 :
    pcp001_odBoxOk 2
      ⟨2021, 2037, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_51 :
    pcp001_odBoxOk 2
      ⟨2037, 2053, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_52 :
    pcp001_odBoxOk 2
      ⟨2053, 2069, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_53 :
    pcp001_odBoxOk 2
      ⟨2069, 2085, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_54 :
    pcp001_odBoxOk 2
      ⟨2085, 2101, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_55 :
    pcp001_odBoxOk 2
      ⟨2101, 2117, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_56 :
    pcp001_odBoxOk 2
      ⟨2117, 2133, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_57 :
    pcp001_odBoxOk 2
      ⟨2133, 2149, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_58 :
    pcp001_odBoxOk 2
      ⟨2149, 2165, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_59 :
    pcp001_odBoxOk 2
      ⟨2165, 2181, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_60 :
    pcp001_odBoxOk 2
      ⟨2181, 2197, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_61 :
    pcp001_odBoxOk 2
      ⟨2197, 2229, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_62 :
    pcp001_odBoxOk 2
      ⟨2229, 2261, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_63 :
    pcp001_odBoxOk 2
      ⟨2261, 2293, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_64 :
    pcp001_odBoxOk 2
      ⟨2293, 2325, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_65 :
    pcp001_odBoxOk 2
      ⟨2325, 2357, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_66 :
    pcp001_odBoxOk 2
      ⟨2357, 2389, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_67 :
    pcp001_odBoxOk 2
      ⟨2389, 2421, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_68 :
    pcp001_odBoxOk 2
      ⟨2421, 2453, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_69 :
    pcp001_odBoxOk 2
      ⟨2453, 2485, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_70 :
    pcp001_odBoxOk 2
      ⟨2485, 2517, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_71 :
    pcp001_odBoxOk 2
      ⟨2517, 2549, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_72 :
    pcp001_odBoxOk 2
      ⟨2549, 2581, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_73 :
    pcp001_odBoxOk 2
      ⟨2581, 2613, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_74 :
    pcp001_odBoxOk 2
      ⟨2613, 2645, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_75 :
    pcp001_odBoxOk 2
      ⟨2645, 2677, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_76 :
    pcp001_odBoxOk 2
      ⟨2677, 2709, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_77 :
    pcp001_odBoxOk 2
      ⟨2709, 2741, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_78 :
    pcp001_odBoxOk 2
      ⟨2741, 2773, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_79 :
    pcp001_odBoxOk 2
      ⟨2773, 2805, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_80 :
    pcp001_odBoxOk 2
      ⟨2805, 2837, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_81 :
    pcp001_odBoxOk 2
      ⟨2837, 2869, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_82 :
    pcp001_odBoxOk 2
      ⟨2869, 2901, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_83 :
    pcp001_odBoxOk 2
      ⟨2901, 2933, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_84 :
    pcp001_odBoxOk 2
      ⟨2933, 2997, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_85 :
    pcp001_odBoxOk 2
      ⟨2997, 3061, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_86 :
    pcp001_odBoxOk 2
      ⟨3061, 3125, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_87 :
    pcp001_odBoxOk 2
      ⟨3125, 3189, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_88 :
    pcp001_odBoxOk 2
      ⟨3189, 3253, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_89 :
    pcp001_odBoxOk 2
      ⟨3253, 3317, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_90 :
    pcp001_odBoxOk 2
      ⟨3317, 3381, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_91 :
    pcp001_odBoxOk 2
      ⟨3381, 3445, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_92 :
    pcp001_odBoxOk 2
      ⟨3445, 3509, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_93 :
    pcp001_odBoxOk 2
      ⟨3509, 3573, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_94 :
    pcp001_odBoxOk 2
      ⟨3573, 3637, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_95 :
    pcp001_odBoxOk 2
      ⟨3637, 3701, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_96 :
    pcp001_odBoxOk 2
      ⟨3701, 3765, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_97 :
    pcp001_odBoxOk 2
      ⟨3765, 3829, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_98 :
    pcp001_odBoxOk 2
      ⟨3829, 3893, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_99 :
    pcp001_odBoxOk 2
      ⟨3893, 3957, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_100 :
    pcp001_odBoxOk 2
      ⟨3957, 4021, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_101 :
    pcp001_odBoxOk 2
      ⟨4021, 4149, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_102 :
    pcp001_odBoxOk 2
      ⟨4149, 4277, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_103 :
    pcp001_odBoxOk 2
      ⟨4277, 4405, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_104 :
    pcp001_odBoxOk 2
      ⟨4405, 4533, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_105 :
    pcp001_odBoxOk 2
      ⟨4533, 4661, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_106 :
    pcp001_odBoxOk 2
      ⟨4661, 4789, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_107 :
    pcp001_odBoxOk 2
      ⟨4789, 4917, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_108 :
    pcp001_odBoxOk 2
      ⟨4917, 5045, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_109 :
    pcp001_odBoxOk 2
      ⟨5045, 5173, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_110 :
    pcp001_odBoxOk 2
      ⟨5173, 5301, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_111 :
    pcp001_odBoxOk 2
      ⟨5301, 5429, 256, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_112 :
    pcp001_odBoxOk 2
      ⟨5429, 5557, 256, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_113 :
    pcp001_odBoxOk 2
      ⟨5557, 5685, 256, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_114 :
    pcp001_odBoxOk 2
      ⟨5685, 5813, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_115 :
    pcp001_odBoxOk 2
      ⟨5813, 5941, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_116 :
    pcp001_odBoxOk 2
      ⟨5941, 6197, 256, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_117 :
    pcp001_odBoxOk 2
      ⟨6197, 6453, 256, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_118 :
    pcp001_odBoxOk 2
      ⟨6453, 6709, 256, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_119 :
    pcp001_odBoxOk 2
      ⟨6709, 6965, 256, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_120 :
    pcp001_odBoxOk 2
      ⟨6965, 7221, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_121 :
    pcp001_odBoxOk 2
      ⟨7221, 7477, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_122 :
    pcp001_odBoxOk 2
      ⟨7477, 7733, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_123 :
    pcp001_odBoxOk 2
      ⟨7733, 7989, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_124 :
    pcp001_odBoxOk 2
      ⟨7989, 8245, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_125 :
    pcp001_odBoxOk 2
      ⟨8245, 8501, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_126 :
    pcp001_odBoxOk 2
      ⟨8501, 8757, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_127 :
    pcp001_odBoxOk 2
      ⟨8757, 9013, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_128 :
    pcp001_odBoxOk 2
      ⟨9013, 9269, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_129 :
    pcp001_odBoxOk 2
      ⟨9269, 9525, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_130 :
    pcp001_odBoxOk 2
      ⟨9525, 9781, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_131 :
    pcp001_odBoxOk 2
      ⟨9781, 10293, 256, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_132 :
    pcp001_odBoxOk 2
      ⟨10293, 10805, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_133 :
    pcp001_odBoxOk 2
      ⟨10805, 11317, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_134 :
    pcp001_odBoxOk 2
      ⟨22634, 23605, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od2_s1_135 :
    pcp001_odBoxOk 2
      ⟨23605, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp001_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨1382, 1383, 256, 49, 17, 2, false⟩, ⟨1383, 1385, 256, 43, 14, 2, false⟩,
   ⟨1385, 1389, 256, 43, 13, 2, false⟩, ⟨1389, 1393, 256, 43, 13, 1, false⟩,
   ⟨1393, 1397, 256, 43, 12, 1, false⟩, ⟨1397, 1405, 256, 43, 13, 2, false⟩,
   ⟨1405, 1413, 256, 43, 12, 1, false⟩, ⟨1413, 1421, 256, 43, 11, 1, false⟩,
   ⟨1421, 1429, 256, 43, 11, 1, false⟩, ⟨1429, 1437, 256, 43, 11, 1, false⟩,
   ⟨1437, 1445, 256, 43, 11, 1, false⟩, ⟨1445, 1453, 256, 43, 11, 1, false⟩,
   ⟨1453, 1461, 256, 43, 10, 1, false⟩, ⟨1461, 1469, 256, 43, 10, 1, false⟩,
   ⟨1469, 1477, 256, 43, 10, 1, false⟩, ⟨1477, 1485, 256, 43, 10, 1, false⟩,
   ⟨1485, 1493, 256, 43, 9, 1, false⟩, ⟨1493, 1509, 256, 43, 13, 2, false⟩,
   ⟨1509, 1525, 256, 43, 11, 1, false⟩, ⟨1525, 1541, 256, 43, 11, 1, false⟩,
   ⟨1541, 1557, 256, 42, 11, 1, false⟩, ⟨1557, 1573, 256, 42, 10, 1, false⟩,
   ⟨1573, 1589, 256, 42, 10, 1, false⟩, ⟨1589, 1605, 256, 42, 10, 1, false⟩,
   ⟨1605, 1621, 256, 42, 9, 1, false⟩, ⟨1621, 1637, 256, 42, 9, 1, false⟩,
   ⟨1637, 1653, 256, 42, 9, 1, false⟩, ⟨1653, 1669, 256, 42, 9, 1, false⟩,
   ⟨1669, 1685, 256, 42, 9, 1, false⟩, ⟨1685, 1701, 256, 42, 9, 1, false⟩,
   ⟨1701, 1717, 256, 42, 9, 1, false⟩, ⟨1717, 1733, 256, 42, 9, 1, false⟩,
   ⟨1733, 1749, 256, 42, 9, 1, false⟩, ⟨1749, 1765, 256, 42, 9, 1, false⟩,
   ⟨1765, 1781, 256, 42, 9, 1, false⟩, ⟨1781, 1797, 256, 42, 9, 1, false⟩,
   ⟨1797, 1813, 256, 41, 9, 1, false⟩, ⟨1813, 1829, 256, 41, 9, 1, false⟩,
   ⟨1829, 1845, 256, 41, 9, 1, false⟩, ⟨1845, 1861, 256, 41, 9, 1, false⟩,
   ⟨1861, 1877, 256, 41, 8, 1, false⟩, ⟨1877, 1893, 256, 41, 8, 1, false⟩,
   ⟨1893, 1909, 256, 41, 8, 1, false⟩, ⟨1909, 1925, 256, 41, 8, 1, false⟩,
   ⟨1925, 1941, 256, 41, 8, 1, false⟩, ⟨1941, 1957, 256, 41, 8, 1, false⟩,
   ⟨1957, 1973, 256, 41, 7, 1, false⟩, ⟨1973, 1989, 256, 41, 7, 1, false⟩,
   ⟨1989, 2005, 256, 41, 7, 1, false⟩, ⟨2005, 2021, 256, 41, 7, 1, false⟩,
   ⟨2021, 2037, 256, 41, 7, 1, false⟩, ⟨2037, 2053, 256, 41, 7, 1, false⟩,
   ⟨2053, 2069, 256, 40, 7, 1, false⟩, ⟨2069, 2085, 256, 40, 7, 1, false⟩,
   ⟨2085, 2101, 256, 40, 7, 1, false⟩, ⟨2101, 2117, 256, 40, 7, 1, false⟩,
   ⟨2117, 2133, 256, 40, 7, 1, false⟩, ⟨2133, 2149, 256, 40, 7, 1, false⟩,
   ⟨2149, 2165, 256, 40, 7, 1, false⟩, ⟨2165, 2181, 256, 40, 7, 1, false⟩]
def pcp001_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨2181, 2197, 256, 40, 7, 1, false⟩, ⟨2197, 2229, 256, 40, 13, 1, false⟩,
   ⟨2229, 2261, 256, 40, 9, 1, false⟩, ⟨2261, 2293, 256, 40, 9, 1, false⟩,
   ⟨2293, 2325, 256, 40, 9, 1, false⟩, ⟨2325, 2357, 256, 39, 8, 1, false⟩,
   ⟨2357, 2389, 256, 39, 7, 1, false⟩, ⟨2389, 2421, 256, 39, 7, 1, false⟩,
   ⟨2421, 2453, 256, 39, 7, 1, false⟩, ⟨2453, 2485, 256, 39, 7, 1, false⟩,
   ⟨2485, 2517, 256, 39, 7, 1, false⟩, ⟨2517, 2549, 256, 39, 7, 1, false⟩,
   ⟨2549, 2581, 256, 39, 7, 1, false⟩, ⟨2581, 2613, 256, 38, 7, 1, false⟩,
   ⟨2613, 2645, 256, 38, 7, 1, false⟩, ⟨2645, 2677, 256, 38, 7, 1, false⟩,
   ⟨2677, 2709, 256, 38, 6, 1, false⟩, ⟨2709, 2741, 256, 38, 6, 1, false⟩,
   ⟨2741, 2773, 256, 38, 5, 1, false⟩, ⟨2773, 2805, 256, 38, 5, 1, false⟩,
   ⟨2805, 2837, 256, 38, 5, 1, false⟩, ⟨2837, 2869, 256, 37, 5, 1, false⟩,
   ⟨2869, 2901, 256, 37, 5, 1, false⟩, ⟨2901, 2933, 256, 37, 5, 1, false⟩,
   ⟨2933, 2997, 256, 37, 8, 1, false⟩, ⟨2997, 3061, 256, 37, 7, 1, false⟩,
   ⟨3061, 3125, 256, 37, 7, 1, false⟩, ⟨3125, 3189, 256, 36, 6, 1, false⟩,
   ⟨3189, 3253, 256, 36, 6, 1, false⟩, ⟨3253, 3317, 256, 36, 5, 1, false⟩,
   ⟨3317, 3381, 256, 36, 5, 1, false⟩, ⟨3381, 3445, 256, 35, 5, 1, false⟩,
   ⟨3445, 3509, 256, 35, 5, 1, false⟩, ⟨3509, 3573, 256, 35, 5, 1, false⟩,
   ⟨3573, 3637, 256, 35, 5, 1, false⟩, ⟨3637, 3701, 256, 34, 5, 1, false⟩,
   ⟨3701, 3765, 256, 34, 5, 1, false⟩, ⟨3765, 3829, 256, 34, 5, 1, false⟩,
   ⟨3829, 3893, 256, 34, 5, 1, false⟩, ⟨3893, 3957, 256, 33, 5, 1, false⟩,
   ⟨3957, 4021, 256, 33, 5, 1, false⟩, ⟨4021, 4149, 256, 33, 7, 1, false⟩,
   ⟨4149, 4277, 256, 32, 6, 1, false⟩, ⟨4277, 4405, 256, 32, 5, 1, false⟩,
   ⟨4405, 4533, 256, 31, 5, 1, false⟩, ⟨4533, 4661, 256, 31, 5, 1, false⟩,
   ⟨4661, 4789, 256, 30, 5, 1, false⟩, ⟨4789, 4917, 256, 30, 5, 1, false⟩,
   ⟨4917, 5045, 256, 29, 5, 1, false⟩, ⟨5045, 5173, 256, 29, 5, 1, false⟩,
   ⟨5173, 5301, 256, 28, 5, 1, false⟩, ⟨5301, 5429, 256, 28, 4, 1, false⟩,
   ⟨5429, 5557, 256, 27, 4, 1, false⟩, ⟨5557, 5685, 256, 27, 4, 1, false⟩,
   ⟨5685, 5813, 256, 26, 5, 0, false⟩, ⟨5813, 5941, 256, 26, 5, 0, false⟩,
   ⟨5941, 6197, 256, 25, 8, 1, false⟩, ⟨6197, 6453, 256, 24, 5, 1, false⟩,
   ⟨6453, 6709, 256, 23, 5, 1, false⟩, ⟨6709, 6965, 256, 22, 5, 1, false⟩]
def pcp001_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨6965, 7221, 256, 21, 5, 0, false⟩, ⟨7221, 7477, 256, 20, 5, 0, false⟩,
   ⟨7477, 7733, 256, 19, 5, 0, false⟩, ⟨7733, 7989, 256, 18, 5, 0, false⟩,
   ⟨7989, 8245, 256, 17, 5, 0, false⟩, ⟨8245, 8501, 256, 16, 5, 0, false⟩,
   ⟨8501, 8757, 256, 15, 4, 0, false⟩, ⟨8757, 9013, 256, 14, 4, 0, false⟩,
   ⟨9013, 9269, 256, 13, 4, 0, false⟩, ⟨9269, 9525, 256, 12, 4, 0, false⟩,
   ⟨9525, 9781, 256, 11, 4, 0, false⟩, ⟨9781, 10293, 256, 10, 7, 1, false⟩,
   ⟨10293, 10805, 256, 8, 6, 0, false⟩, ⟨10805, 11317, 256, 6, 5, 0, false⟩,
   ⟨22634, 23605, 512, 4, 4, 0, false⟩, ⟨23605, 24576, 512, 2, 2, 0, false⟩]
def pcp001_od2_s1_boxes : List OddFastBox :=
  pcp001_od2_s1_boxes_c0 ++ pcp001_od2_s1_boxes_c1 ++ pcp001_od2_s1_boxes_c2
private theorem pcp001_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 2 48 1 24576 512
      2181 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 2 48 1 24576 512
      1382 256 (pcp001_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_59 <|
  hr
private theorem pcp001_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 2 48 1 24576 512
      6965 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 2 48 1 24576 512
      2181 256 (pcp001_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_119 <|
  hr
private theorem pcp001_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 2 48 1 24576 512
      6965 256 pcp001_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od2_s1_135 <|
  checkOddSegFast_nil (by decide)
theorem pcp001_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 2 48 1 24576 512
      1382 256 pcp001_od2_s1_boxes = true :=
  pcp001_od2_s1_ok_s0 <|
  pcp001_od2_s1_ok_s1 <|
  pcp001_od2_s1_ok_last

theorem pcp001_od2_s1 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 2
        1382 256 24576 512) :=
  pcp001_oddSeg 2 1382 256 (by decide) 24576 512 (by decide)
    pcp001_od2_s1_boxes rfl pcp001_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
