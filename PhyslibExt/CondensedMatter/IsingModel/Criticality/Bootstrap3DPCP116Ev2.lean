/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP116Core

/-!
# Parent Even Continuum Chunk 2 for `[509/1000,1021/2000]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp116_ev4_s0_0 :
    pcp116_evBoxOk 4
      ⟨320, 321, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_1 :
    pcp116_evBoxOk 4
      ⟨321, 323, 64, 22, 6, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_2 :
    pcp116_evBoxOk 4
      ⟨323, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_3 :
    pcp116_evBoxOk 4
      ⟨325, 327, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_4 :
    pcp116_evBoxOk 4
      ⟨327, 328, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_5 :
    pcp116_evBoxOk 4
      ⟨328, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_6 :
    pcp116_evBoxOk 4
      ⟨329, 330, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_7 :
    pcp116_evBoxOk 4
      ⟨330, 331, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_8 :
    pcp116_evBoxOk 4
      ⟨331, 332, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_9 :
    pcp116_evBoxOk 4
      ⟨664, 665, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_10 :
    pcp116_evBoxOk 4
      ⟨665, 666, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_11 :
    pcp116_evBoxOk 4
      ⟨666, 667, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_12 :
    pcp116_evBoxOk 4
      ⟨667, 668, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_13 :
    pcp116_evBoxOk 4
      ⟨668, 669, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_14 :
    pcp116_evBoxOk 4
      ⟨1338, 1339, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_15 :
    pcp116_evBoxOk 4
      ⟨1339, 1340, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_16 :
    pcp116_evBoxOk 4
      ⟨1340, 1341, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_17 :
    pcp116_evBoxOk 4
      ⟨2682, 2683, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s0_18 :
    pcp116_evBoxOk 4
      ⟨2683, 2684, 512, 26, 9, 2⟩ = true := by
  decide +kernel
def pcp116_ev4_s0_boxes : List EvenFastBox :=
  [⟨320, 321, 64, 22, 6, 1⟩, ⟨321, 323, 64, 22, 6, 2⟩, ⟨323, 325, 64, 22, 6, 1⟩,
   ⟨325, 327, 64, 22, 7, 2⟩, ⟨327, 328, 64, 22, 6, 1⟩, ⟨328, 329, 64, 22, 6, 1⟩,
   ⟨329, 330, 64, 22, 7, 1⟩, ⟨330, 331, 64, 22, 7, 1⟩, ⟨331, 332, 64, 22, 7, 2⟩,
   ⟨664, 665, 128, 22, 7, 1⟩, ⟨665, 666, 128, 22, 7, 1⟩, ⟨666, 667, 128, 22, 8, 1⟩,
   ⟨667, 668, 128, 22, 7, 2⟩, ⟨668, 669, 128, 22, 8, 2⟩, ⟨1338, 1339, 256, 26, 7, 2⟩,
   ⟨1339, 1340, 256, 26, 8, 2⟩, ⟨1340, 1341, 256, 26, 8, 2⟩, ⟨2682, 2683, 512, 26, 8, 2⟩,
   ⟨2683, 2684, 512, 26, 9, 2⟩]
theorem pcp116_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 2684 512 320 64 pcp116_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp116_ev4_s0 :
    OnRect 1018 1021 2505 2525 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp116_alpha 48 1 4
        320 64 2684 512) :=
  pcp116_evenSeg 4 320 64 (by decide) 2684 512 (by decide)
    pcp116_ev4_s0_boxes rfl pcp116_ev4_s0_ok

theorem pcp116_ev4_s1_0 :
    pcp116_evBoxOk 4
      ⟨1350, 1351, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_1 :
    pcp116_evBoxOk 4
      ⟨1351, 1353, 256, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_2 :
    pcp116_evBoxOk 4
      ⟨1353, 1355, 256, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_3 :
    pcp116_evBoxOk 4
      ⟨1355, 1357, 256, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_4 :
    pcp116_evBoxOk 4
      ⟨1357, 1359, 256, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_5 :
    pcp116_evBoxOk 4
      ⟨1359, 1361, 256, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_6 :
    pcp116_evBoxOk 4
      ⟨1361, 1363, 256, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_7 :
    pcp116_evBoxOk 4
      ⟨1363, 1367, 256, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_8 :
    pcp116_evBoxOk 4
      ⟨1367, 1371, 256, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_9 :
    pcp116_evBoxOk 4
      ⟨1371, 1375, 256, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_10 :
    pcp116_evBoxOk 4
      ⟨1375, 1379, 256, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_11 :
    pcp116_evBoxOk 4
      ⟨1379, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_12 :
    pcp116_evBoxOk 4
      ⟨1383, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_13 :
    pcp116_evBoxOk 4
      ⟨1387, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_14 :
    pcp116_evBoxOk 4
      ⟨1391, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_15 :
    pcp116_evBoxOk 4
      ⟨1395, 1403, 256, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_16 :
    pcp116_evBoxOk 4
      ⟨1403, 1411, 256, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_17 :
    pcp116_evBoxOk 4
      ⟨1411, 1419, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_18 :
    pcp116_evBoxOk 4
      ⟨1419, 1427, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_19 :
    pcp116_evBoxOk 4
      ⟨1427, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_20 :
    pcp116_evBoxOk 4
      ⟨1435, 1443, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_21 :
    pcp116_evBoxOk 4
      ⟨1443, 1451, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_22 :
    pcp116_evBoxOk 4
      ⟨1451, 1459, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_23 :
    pcp116_evBoxOk 4
      ⟨1459, 1467, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_24 :
    pcp116_evBoxOk 4
      ⟨1467, 1475, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_25 :
    pcp116_evBoxOk 4
      ⟨1475, 1483, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_26 :
    pcp116_evBoxOk 4
      ⟨1483, 1491, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_27 :
    pcp116_evBoxOk 4
      ⟨1491, 1499, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_28 :
    pcp116_evBoxOk 4
      ⟨1499, 1507, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_29 :
    pcp116_evBoxOk 4
      ⟨1507, 1515, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_30 :
    pcp116_evBoxOk 4
      ⟨1515, 1523, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_31 :
    pcp116_evBoxOk 4
      ⟨1523, 1531, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_32 :
    pcp116_evBoxOk 4
      ⟨1531, 1539, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_33 :
    pcp116_evBoxOk 4
      ⟨1539, 1547, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_34 :
    pcp116_evBoxOk 4
      ⟨1547, 1555, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_35 :
    pcp116_evBoxOk 4
      ⟨1555, 1563, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_36 :
    pcp116_evBoxOk 4
      ⟨1563, 1571, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_37 :
    pcp116_evBoxOk 4
      ⟨1571, 1579, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_38 :
    pcp116_evBoxOk 4
      ⟨1579, 1587, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_39 :
    pcp116_evBoxOk 4
      ⟨1587, 1595, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_40 :
    pcp116_evBoxOk 4
      ⟨1595, 1603, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_41 :
    pcp116_evBoxOk 4
      ⟨1603, 1611, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_42 :
    pcp116_evBoxOk 4
      ⟨1611, 1619, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_43 :
    pcp116_evBoxOk 4
      ⟨1619, 1627, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_44 :
    pcp116_evBoxOk 4
      ⟨1627, 1635, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_45 :
    pcp116_evBoxOk 4
      ⟨1635, 1643, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_46 :
    pcp116_evBoxOk 4
      ⟨1643, 1651, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_47 :
    pcp116_evBoxOk 4
      ⟨1651, 1659, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_48 :
    pcp116_evBoxOk 4
      ⟨1659, 1667, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_49 :
    pcp116_evBoxOk 4
      ⟨1667, 1675, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_50 :
    pcp116_evBoxOk 4
      ⟨1675, 1683, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_51 :
    pcp116_evBoxOk 4
      ⟨1683, 1691, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_52 :
    pcp116_evBoxOk 4
      ⟨1691, 1699, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_53 :
    pcp116_evBoxOk 4
      ⟨1699, 1707, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_54 :
    pcp116_evBoxOk 4
      ⟨1707, 1715, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_55 :
    pcp116_evBoxOk 4
      ⟨1715, 1723, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_56 :
    pcp116_evBoxOk 4
      ⟨1723, 1731, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_57 :
    pcp116_evBoxOk 4
      ⟨1731, 1739, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_58 :
    pcp116_evBoxOk 4
      ⟨1739, 1747, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_59 :
    pcp116_evBoxOk 4
      ⟨1747, 1755, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_60 :
    pcp116_evBoxOk 4
      ⟨1755, 1763, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_61 :
    pcp116_evBoxOk 4
      ⟨1763, 1771, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_62 :
    pcp116_evBoxOk 4
      ⟨1771, 1779, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_63 :
    pcp116_evBoxOk 4
      ⟨1779, 1787, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_64 :
    pcp116_evBoxOk 4
      ⟨1787, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_65 :
    pcp116_evBoxOk 4
      ⟨1795, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_66 :
    pcp116_evBoxOk 4
      ⟨1803, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_67 :
    pcp116_evBoxOk 4
      ⟨1811, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_68 :
    pcp116_evBoxOk 4
      ⟨1819, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_69 :
    pcp116_evBoxOk 4
      ⟨1827, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_70 :
    pcp116_evBoxOk 4
      ⟨1835, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_71 :
    pcp116_evBoxOk 4
      ⟨1843, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_72 :
    pcp116_evBoxOk 4
      ⟨1851, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_73 :
    pcp116_evBoxOk 4
      ⟨1859, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_74 :
    pcp116_evBoxOk 4
      ⟨1867, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_75 :
    pcp116_evBoxOk 4
      ⟨1875, 1883, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_76 :
    pcp116_evBoxOk 4
      ⟨1883, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_77 :
    pcp116_evBoxOk 4
      ⟨1891, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_78 :
    pcp116_evBoxOk 4
      ⟨1899, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_79 :
    pcp116_evBoxOk 4
      ⟨1907, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_80 :
    pcp116_evBoxOk 4
      ⟨1915, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_81 :
    pcp116_evBoxOk 4
      ⟨1923, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_82 :
    pcp116_evBoxOk 4
      ⟨1931, 1939, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_83 :
    pcp116_evBoxOk 4
      ⟨1939, 1947, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_84 :
    pcp116_evBoxOk 4
      ⟨1947, 1955, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_85 :
    pcp116_evBoxOk 4
      ⟨1955, 1963, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_86 :
    pcp116_evBoxOk 4
      ⟨1963, 1971, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_87 :
    pcp116_evBoxOk 4
      ⟨1971, 1979, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_88 :
    pcp116_evBoxOk 4
      ⟨1979, 1987, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_89 :
    pcp116_evBoxOk 4
      ⟨1987, 1995, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_90 :
    pcp116_evBoxOk 4
      ⟨1995, 2003, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_91 :
    pcp116_evBoxOk 4
      ⟨2003, 2011, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_92 :
    pcp116_evBoxOk 4
      ⟨2011, 2019, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_93 :
    pcp116_evBoxOk 4
      ⟨2019, 2027, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_94 :
    pcp116_evBoxOk 4
      ⟨2027, 2035, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_95 :
    pcp116_evBoxOk 4
      ⟨2035, 2043, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_96 :
    pcp116_evBoxOk 4
      ⟨2043, 2051, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_97 :
    pcp116_evBoxOk 4
      ⟨2051, 2059, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_98 :
    pcp116_evBoxOk 4
      ⟨2059, 2067, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_99 :
    pcp116_evBoxOk 4
      ⟨2067, 2075, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_100 :
    pcp116_evBoxOk 4
      ⟨2075, 2083, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_101 :
    pcp116_evBoxOk 4
      ⟨2083, 2091, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_102 :
    pcp116_evBoxOk 4
      ⟨2091, 2099, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_103 :
    pcp116_evBoxOk 4
      ⟨2099, 2107, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_104 :
    pcp116_evBoxOk 4
      ⟨2107, 2115, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_105 :
    pcp116_evBoxOk 4
      ⟨2115, 2123, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_106 :
    pcp116_evBoxOk 4
      ⟨2123, 2131, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_107 :
    pcp116_evBoxOk 4
      ⟨2131, 2139, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_108 :
    pcp116_evBoxOk 4
      ⟨2139, 2147, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_109 :
    pcp116_evBoxOk 4
      ⟨2147, 2155, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_110 :
    pcp116_evBoxOk 4
      ⟨2155, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_111 :
    pcp116_evBoxOk 4
      ⟨2163, 2171, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_112 :
    pcp116_evBoxOk 4
      ⟨2171, 2179, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_113 :
    pcp116_evBoxOk 4
      ⟨2179, 2187, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_114 :
    pcp116_evBoxOk 4
      ⟨2187, 2195, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_115 :
    pcp116_evBoxOk 4
      ⟨2195, 2203, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_116 :
    pcp116_evBoxOk 4
      ⟨2203, 2211, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_117 :
    pcp116_evBoxOk 4
      ⟨2211, 2219, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_118 :
    pcp116_evBoxOk 4
      ⟨2219, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_119 :
    pcp116_evBoxOk 4
      ⟨2227, 2235, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_120 :
    pcp116_evBoxOk 4
      ⟨2235, 2243, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_121 :
    pcp116_evBoxOk 4
      ⟨2243, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_122 :
    pcp116_evBoxOk 4
      ⟨2251, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_123 :
    pcp116_evBoxOk 4
      ⟨2259, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_124 :
    pcp116_evBoxOk 4
      ⟨2267, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_125 :
    pcp116_evBoxOk 4
      ⟨2275, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_126 :
    pcp116_evBoxOk 4
      ⟨2283, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_127 :
    pcp116_evBoxOk 4
      ⟨2291, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_128 :
    pcp116_evBoxOk 4
      ⟨2299, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_129 :
    pcp116_evBoxOk 4
      ⟨2307, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_130 :
    pcp116_evBoxOk 4
      ⟨2315, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_131 :
    pcp116_evBoxOk 4
      ⟨2323, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_132 :
    pcp116_evBoxOk 4
      ⟨2331, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_133 :
    pcp116_evBoxOk 4
      ⟨2339, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_134 :
    pcp116_evBoxOk 4
      ⟨2347, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_135 :
    pcp116_evBoxOk 4
      ⟨2355, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_136 :
    pcp116_evBoxOk 4
      ⟨2363, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_137 :
    pcp116_evBoxOk 4
      ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_138 :
    pcp116_evBoxOk 4
      ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_139 :
    pcp116_evBoxOk 4
      ⟨2387, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_140 :
    pcp116_evBoxOk 4
      ⟨2395, 2403, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_141 :
    pcp116_evBoxOk 4
      ⟨2403, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_142 :
    pcp116_evBoxOk 4
      ⟨2411, 2419, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_143 :
    pcp116_evBoxOk 4
      ⟨2419, 2427, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_144 :
    pcp116_evBoxOk 4
      ⟨2427, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_145 :
    pcp116_evBoxOk 4
      ⟨2435, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_146 :
    pcp116_evBoxOk 4
      ⟨2443, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_147 :
    pcp116_evBoxOk 4
      ⟨2451, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_148 :
    pcp116_evBoxOk 4
      ⟨2459, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_149 :
    pcp116_evBoxOk 4
      ⟨2467, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_150 :
    pcp116_evBoxOk 4
      ⟨2475, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_151 :
    pcp116_evBoxOk 4
      ⟨2483, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_152 :
    pcp116_evBoxOk 4
      ⟨2491, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_153 :
    pcp116_evBoxOk 4
      ⟨2499, 2507, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_154 :
    pcp116_evBoxOk 4
      ⟨2507, 2523, 256, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_155 :
    pcp116_evBoxOk 4
      ⟨2523, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_156 :
    pcp116_evBoxOk 4
      ⟨2539, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_157 :
    pcp116_evBoxOk 4
      ⟨2555, 2571, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_158 :
    pcp116_evBoxOk 4
      ⟨2571, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_159 :
    pcp116_evBoxOk 4
      ⟨2587, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_160 :
    pcp116_evBoxOk 4
      ⟨2603, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_161 :
    pcp116_evBoxOk 4
      ⟨2619, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_162 :
    pcp116_evBoxOk 4
      ⟨2635, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_163 :
    pcp116_evBoxOk 4
      ⟨2651, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_164 :
    pcp116_evBoxOk 4
      ⟨2667, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_165 :
    pcp116_evBoxOk 4
      ⟨2683, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_166 :
    pcp116_evBoxOk 4
      ⟨2699, 2715, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_167 :
    pcp116_evBoxOk 4
      ⟨2715, 2731, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_168 :
    pcp116_evBoxOk 4
      ⟨2731, 2747, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_169 :
    pcp116_evBoxOk 4
      ⟨2747, 2763, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_170 :
    pcp116_evBoxOk 4
      ⟨2763, 2779, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_171 :
    pcp116_evBoxOk 4
      ⟨2779, 2795, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_172 :
    pcp116_evBoxOk 4
      ⟨2795, 2811, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_173 :
    pcp116_evBoxOk 4
      ⟨2811, 2827, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_174 :
    pcp116_evBoxOk 4
      ⟨2827, 2843, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_175 :
    pcp116_evBoxOk 4
      ⟨2843, 2859, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_176 :
    pcp116_evBoxOk 4
      ⟨2859, 2875, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_177 :
    pcp116_evBoxOk 4
      ⟨2875, 2907, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_178 :
    pcp116_evBoxOk 4
      ⟨2907, 2939, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_179 :
    pcp116_evBoxOk 4
      ⟨2939, 2971, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_180 :
    pcp116_evBoxOk 4
      ⟨2971, 3003, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_181 :
    pcp116_evBoxOk 4
      ⟨3003, 3035, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_182 :
    pcp116_evBoxOk 4
      ⟨3035, 3067, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_183 :
    pcp116_evBoxOk 4
      ⟨3067, 3099, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_184 :
    pcp116_evBoxOk 4
      ⟨3099, 3131, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_185 :
    pcp116_evBoxOk 4
      ⟨3131, 3163, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_186 :
    pcp116_evBoxOk 4
      ⟨3163, 3195, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_187 :
    pcp116_evBoxOk 4
      ⟨3195, 3227, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_188 :
    pcp116_evBoxOk 4
      ⟨3227, 3259, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_189 :
    pcp116_evBoxOk 4
      ⟨3259, 3291, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_190 :
    pcp116_evBoxOk 4
      ⟨3291, 3323, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_191 :
    pcp116_evBoxOk 4
      ⟨3323, 3355, 256, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_192 :
    pcp116_evBoxOk 4
      ⟨3355, 3387, 256, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_193 :
    pcp116_evBoxOk 4
      ⟨3387, 3419, 256, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_194 :
    pcp116_evBoxOk 4
      ⟨3419, 3483, 256, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_195 :
    pcp116_evBoxOk 4
      ⟨3483, 3547, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_196 :
    pcp116_evBoxOk 4
      ⟨3547, 3611, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_197 :
    pcp116_evBoxOk 4
      ⟨3611, 3675, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_198 :
    pcp116_evBoxOk 4
      ⟨3675, 3739, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_199 :
    pcp116_evBoxOk 4
      ⟨3739, 3803, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_200 :
    pcp116_evBoxOk 4
      ⟨3803, 3867, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_201 :
    pcp116_evBoxOk 4
      ⟨3867, 3931, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_202 :
    pcp116_evBoxOk 4
      ⟨3931, 3995, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_203 :
    pcp116_evBoxOk 4
      ⟨3995, 4059, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_204 :
    pcp116_evBoxOk 4
      ⟨4059, 4123, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_205 :
    pcp116_evBoxOk 4
      ⟨4123, 4187, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_206 :
    pcp116_evBoxOk 4
      ⟨4187, 4251, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_207 :
    pcp116_evBoxOk 4
      ⟨4251, 4315, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_208 :
    pcp116_evBoxOk 4
      ⟨4315, 4379, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_209 :
    pcp116_evBoxOk 4
      ⟨4379, 4443, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_210 :
    pcp116_evBoxOk 4
      ⟨4443, 4507, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_211 :
    pcp116_evBoxOk 4
      ⟨4507, 4571, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_212 :
    pcp116_evBoxOk 4
      ⟨4571, 4699, 256, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_213 :
    pcp116_evBoxOk 4
      ⟨4699, 4827, 256, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_214 :
    pcp116_evBoxOk 4
      ⟨4827, 4955, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_215 :
    pcp116_evBoxOk 4
      ⟨4955, 5083, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_216 :
    pcp116_evBoxOk 4
      ⟨5083, 5211, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_217 :
    pcp116_evBoxOk 4
      ⟨5211, 5339, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_218 :
    pcp116_evBoxOk 4
      ⟨5339, 5467, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_219 :
    pcp116_evBoxOk 4
      ⟨5467, 5595, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_220 :
    pcp116_evBoxOk 4
      ⟨5595, 5723, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_221 :
    pcp116_evBoxOk 4
      ⟨5723, 5851, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_222 :
    pcp116_evBoxOk 4
      ⟨5851, 5979, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_223 :
    pcp116_evBoxOk 4
      ⟨5979, 6107, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_224 :
    pcp116_evBoxOk 4
      ⟨6107, 6235, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_225 :
    pcp116_evBoxOk 4
      ⟨6235, 6363, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_226 :
    pcp116_evBoxOk 4
      ⟨6363, 6491, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_227 :
    pcp116_evBoxOk 4
      ⟨6491, 6619, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_228 :
    pcp116_evBoxOk 4
      ⟨6619, 6747, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_229 :
    pcp116_evBoxOk 4
      ⟨6747, 6875, 256, 11, 2, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_230 :
    pcp116_evBoxOk 4
      ⟨6875, 7131, 256, 11, 4, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_231 :
    pcp116_evBoxOk 4
      ⟨7131, 7387, 256, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_232 :
    pcp116_evBoxOk 4
      ⟨7387, 7643, 256, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_233 :
    pcp116_evBoxOk 4
      ⟨7643, 7899, 256, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_234 :
    pcp116_evBoxOk 4
      ⟨7899, 8155, 256, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_235 :
    pcp116_evBoxOk 4
      ⟨8155, 8411, 256, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_236 :
    pcp116_evBoxOk 4
      ⟨8411, 8667, 256, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_237 :
    pcp116_evBoxOk 4
      ⟨8667, 8923, 256, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_238 :
    pcp116_evBoxOk 4
      ⟨8923, 9179, 256, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_239 :
    pcp116_evBoxOk 4
      ⟨9179, 9435, 256, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_240 :
    pcp116_evBoxOk 4
      ⟨9435, 9691, 256, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_241 :
    pcp116_evBoxOk 4
      ⟨9691, 9947, 256, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_242 :
    pcp116_evBoxOk 4
      ⟨9947, 10203, 256, 5, 2, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_243 :
    pcp116_evBoxOk 4
      ⟨10203, 10459, 256, 5, 2, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_244 :
    pcp116_evBoxOk 4
      ⟨10459, 10715, 256, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_245 :
    pcp116_evBoxOk 4
      ⟨10715, 10971, 256, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_246 :
    pcp116_evBoxOk 4
      ⟨10971, 11227, 256, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_247 :
    pcp116_evBoxOk 4
      ⟨11227, 11483, 256, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_248 :
    pcp116_evBoxOk 4
      ⟨11483, 11739, 256, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_249 :
    pcp116_evBoxOk 4
      ⟨11739, 12251, 256, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp116_ev4_s1_250 :
    pcp116_evBoxOk 4
      ⟨12251, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp116_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨1350, 1351, 256, 26, 7, 2⟩, ⟨1351, 1353, 256, 22, 8, 2⟩, ⟨1353, 1355, 256, 22, 7, 2⟩,
   ⟨1355, 1357, 256, 22, 7, 2⟩, ⟨1357, 1359, 256, 22, 7, 2⟩, ⟨1359, 1361, 256, 22, 7, 1⟩,
   ⟨1361, 1363, 256, 22, 7, 1⟩, ⟨1363, 1367, 256, 22, 7, 2⟩, ⟨1367, 1371, 256, 22, 7, 2⟩,
   ⟨1371, 1375, 256, 22, 7, 1⟩, ⟨1375, 1379, 256, 22, 7, 1⟩, ⟨1379, 1383, 256, 22, 6, 1⟩,
   ⟨1383, 1387, 256, 22, 6, 1⟩, ⟨1387, 1391, 256, 22, 6, 1⟩, ⟨1391, 1395, 256, 22, 6, 1⟩,
   ⟨1395, 1403, 256, 22, 7, 2⟩, ⟨1403, 1411, 256, 22, 7, 1⟩, ⟨1411, 1419, 256, 22, 6, 1⟩,
   ⟨1419, 1427, 256, 22, 6, 1⟩, ⟨1427, 1435, 256, 22, 6, 1⟩, ⟨1435, 1443, 256, 22, 6, 1⟩,
   ⟨1443, 1451, 256, 22, 6, 1⟩, ⟨1451, 1459, 256, 22, 6, 1⟩, ⟨1459, 1467, 256, 22, 5, 1⟩,
   ⟨1467, 1475, 256, 22, 5, 1⟩, ⟨1475, 1483, 256, 22, 5, 1⟩, ⟨1483, 1491, 256, 22, 5, 1⟩,
   ⟨1491, 1499, 256, 22, 5, 1⟩, ⟨1499, 1507, 256, 22, 5, 1⟩, ⟨1507, 1515, 256, 22, 5, 1⟩,
   ⟨1515, 1523, 256, 22, 5, 1⟩, ⟨1523, 1531, 256, 22, 5, 1⟩, ⟨1531, 1539, 256, 22, 5, 1⟩,
   ⟨1539, 1547, 256, 21, 5, 1⟩, ⟨1547, 1555, 256, 21, 5, 1⟩, ⟨1555, 1563, 256, 21, 5, 1⟩,
   ⟨1563, 1571, 256, 21, 5, 1⟩, ⟨1571, 1579, 256, 21, 5, 1⟩, ⟨1579, 1587, 256, 21, 5, 1⟩,
   ⟨1587, 1595, 256, 21, 5, 1⟩, ⟨1595, 1603, 256, 21, 5, 1⟩, ⟨1603, 1611, 256, 21, 5, 1⟩,
   ⟨1611, 1619, 256, 21, 5, 1⟩, ⟨1619, 1627, 256, 21, 5, 1⟩, ⟨1627, 1635, 256, 21, 5, 1⟩,
   ⟨1635, 1643, 256, 21, 5, 1⟩, ⟨1643, 1651, 256, 21, 5, 1⟩, ⟨1651, 1659, 256, 21, 5, 1⟩,
   ⟨1659, 1667, 256, 21, 5, 1⟩, ⟨1667, 1675, 256, 21, 5, 1⟩, ⟨1675, 1683, 256, 21, 5, 1⟩,
   ⟨1683, 1691, 256, 21, 5, 1⟩, ⟨1691, 1699, 256, 21, 5, 1⟩, ⟨1699, 1707, 256, 21, 5, 1⟩,
   ⟨1707, 1715, 256, 21, 5, 1⟩, ⟨1715, 1723, 256, 21, 5, 1⟩, ⟨1723, 1731, 256, 21, 5, 1⟩,
   ⟨1731, 1739, 256, 21, 5, 1⟩, ⟨1739, 1747, 256, 21, 5, 1⟩, ⟨1747, 1755, 256, 21, 6, 1⟩]
def pcp116_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨1755, 1763, 256, 21, 6, 1⟩, ⟨1763, 1771, 256, 21, 6, 1⟩, ⟨1771, 1779, 256, 21, 6, 1⟩,
   ⟨1779, 1787, 256, 21, 6, 1⟩, ⟨1787, 1795, 256, 21, 6, 1⟩, ⟨1795, 1803, 256, 21, 6, 1⟩,
   ⟨1803, 1811, 256, 21, 6, 1⟩, ⟨1811, 1819, 256, 21, 6, 1⟩, ⟨1819, 1827, 256, 21, 6, 1⟩,
   ⟨1827, 1835, 256, 21, 6, 1⟩, ⟨1835, 1843, 256, 21, 6, 1⟩, ⟨1843, 1851, 256, 21, 6, 1⟩,
   ⟨1851, 1859, 256, 21, 6, 1⟩, ⟨1859, 1867, 256, 21, 6, 1⟩, ⟨1867, 1875, 256, 21, 6, 1⟩,
   ⟨1875, 1883, 256, 21, 6, 1⟩, ⟨1883, 1891, 256, 21, 6, 1⟩, ⟨1891, 1899, 256, 21, 6, 1⟩,
   ⟨1899, 1907, 256, 21, 6, 1⟩, ⟨1907, 1915, 256, 21, 6, 1⟩, ⟨1915, 1923, 256, 21, 6, 1⟩,
   ⟨1923, 1931, 256, 21, 6, 1⟩, ⟨1931, 1939, 256, 21, 5, 1⟩, ⟨1939, 1947, 256, 21, 5, 1⟩,
   ⟨1947, 1955, 256, 21, 5, 1⟩, ⟨1955, 1963, 256, 21, 5, 1⟩, ⟨1963, 1971, 256, 21, 5, 1⟩,
   ⟨1971, 1979, 256, 21, 5, 1⟩, ⟨1979, 1987, 256, 21, 5, 1⟩, ⟨1987, 1995, 256, 21, 5, 1⟩,
   ⟨1995, 2003, 256, 21, 5, 1⟩, ⟨2003, 2011, 256, 21, 5, 1⟩, ⟨2011, 2019, 256, 21, 5, 1⟩,
   ⟨2019, 2027, 256, 21, 5, 1⟩, ⟨2027, 2035, 256, 21, 5, 1⟩, ⟨2035, 2043, 256, 21, 5, 1⟩,
   ⟨2043, 2051, 256, 21, 5, 1⟩, ⟨2051, 2059, 256, 20, 5, 1⟩, ⟨2059, 2067, 256, 20, 5, 1⟩,
   ⟨2067, 2075, 256, 20, 5, 1⟩, ⟨2075, 2083, 256, 20, 5, 1⟩, ⟨2083, 2091, 256, 20, 5, 1⟩,
   ⟨2091, 2099, 256, 20, 5, 1⟩, ⟨2099, 2107, 256, 20, 5, 1⟩, ⟨2107, 2115, 256, 20, 5, 1⟩,
   ⟨2115, 2123, 256, 20, 5, 1⟩, ⟨2123, 2131, 256, 20, 5, 1⟩, ⟨2131, 2139, 256, 20, 5, 1⟩,
   ⟨2139, 2147, 256, 20, 5, 1⟩, ⟨2147, 2155, 256, 20, 5, 1⟩, ⟨2155, 2163, 256, 20, 5, 1⟩,
   ⟨2163, 2171, 256, 20, 5, 1⟩, ⟨2171, 2179, 256, 20, 5, 1⟩, ⟨2179, 2187, 256, 20, 5, 1⟩,
   ⟨2187, 2195, 256, 20, 5, 1⟩, ⟨2195, 2203, 256, 20, 5, 1⟩, ⟨2203, 2211, 256, 20, 5, 1⟩,
   ⟨2211, 2219, 256, 20, 5, 1⟩, ⟨2219, 2227, 256, 20, 5, 1⟩, ⟨2227, 2235, 256, 20, 5, 1⟩]
def pcp116_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨2235, 2243, 256, 20, 5, 1⟩, ⟨2243, 2251, 256, 20, 5, 1⟩, ⟨2251, 2259, 256, 20, 5, 1⟩,
   ⟨2259, 2267, 256, 20, 5, 1⟩, ⟨2267, 2275, 256, 20, 5, 1⟩, ⟨2275, 2283, 256, 20, 5, 1⟩,
   ⟨2283, 2291, 256, 20, 5, 1⟩, ⟨2291, 2299, 256, 20, 5, 1⟩, ⟨2299, 2307, 256, 20, 5, 1⟩,
   ⟨2307, 2315, 256, 20, 5, 1⟩, ⟨2315, 2323, 256, 20, 5, 1⟩, ⟨2323, 2331, 256, 20, 5, 1⟩,
   ⟨2331, 2339, 256, 20, 5, 1⟩, ⟨2339, 2347, 256, 20, 5, 1⟩, ⟨2347, 2355, 256, 20, 5, 1⟩,
   ⟨2355, 2363, 256, 20, 5, 1⟩, ⟨2363, 2371, 256, 20, 5, 1⟩, ⟨2371, 2379, 256, 20, 5, 1⟩,
   ⟨2379, 2387, 256, 20, 5, 1⟩, ⟨2387, 2395, 256, 20, 5, 1⟩, ⟨2395, 2403, 256, 20, 5, 1⟩,
   ⟨2403, 2411, 256, 20, 5, 1⟩, ⟨2411, 2419, 256, 20, 5, 1⟩, ⟨2419, 2427, 256, 20, 5, 1⟩,
   ⟨2427, 2435, 256, 20, 5, 1⟩, ⟨2435, 2443, 256, 20, 5, 1⟩, ⟨2443, 2451, 256, 20, 5, 1⟩,
   ⟨2451, 2459, 256, 20, 5, 1⟩, ⟨2459, 2467, 256, 20, 5, 1⟩, ⟨2467, 2475, 256, 20, 5, 1⟩,
   ⟨2475, 2483, 256, 20, 5, 1⟩, ⟨2483, 2491, 256, 20, 5, 1⟩, ⟨2491, 2499, 256, 20, 5, 1⟩,
   ⟨2499, 2507, 256, 20, 5, 1⟩, ⟨2507, 2523, 256, 20, 6, 2⟩, ⟨2523, 2539, 256, 20, 6, 1⟩,
   ⟨2539, 2555, 256, 20, 6, 1⟩, ⟨2555, 2571, 256, 20, 5, 1⟩, ⟨2571, 2587, 256, 19, 5, 1⟩,
   ⟨2587, 2603, 256, 19, 5, 1⟩, ⟨2603, 2619, 256, 19, 5, 1⟩, ⟨2619, 2635, 256, 19, 5, 1⟩,
   ⟨2635, 2651, 256, 19, 5, 1⟩, ⟨2651, 2667, 256, 19, 5, 1⟩, ⟨2667, 2683, 256, 19, 5, 1⟩,
   ⟨2683, 2699, 256, 19, 5, 1⟩, ⟨2699, 2715, 256, 19, 4, 1⟩, ⟨2715, 2731, 256, 19, 4, 1⟩,
   ⟨2731, 2747, 256, 19, 4, 1⟩, ⟨2747, 2763, 256, 19, 4, 1⟩, ⟨2763, 2779, 256, 19, 4, 1⟩,
   ⟨2779, 2795, 256, 19, 4, 1⟩, ⟨2795, 2811, 256, 19, 4, 1⟩, ⟨2811, 2827, 256, 19, 4, 1⟩,
   ⟨2827, 2843, 256, 19, 4, 1⟩, ⟨2843, 2859, 256, 19, 4, 1⟩, ⟨2859, 2875, 256, 19, 4, 1⟩,
   ⟨2875, 2907, 256, 19, 5, 1⟩, ⟨2907, 2939, 256, 19, 5, 1⟩, ⟨2939, 2971, 256, 19, 4, 1⟩]
def pcp116_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨2971, 3003, 256, 19, 4, 1⟩, ⟨3003, 3035, 256, 19, 4, 1⟩, ⟨3035, 3067, 256, 19, 4, 1⟩,
   ⟨3067, 3099, 256, 19, 4, 1⟩, ⟨3099, 3131, 256, 18, 4, 1⟩, ⟨3131, 3163, 256, 18, 4, 1⟩,
   ⟨3163, 3195, 256, 18, 4, 1⟩, ⟨3195, 3227, 256, 18, 4, 1⟩, ⟨3227, 3259, 256, 18, 4, 1⟩,
   ⟨3259, 3291, 256, 18, 4, 1⟩, ⟨3291, 3323, 256, 18, 4, 1⟩, ⟨3323, 3355, 256, 18, 3, 1⟩,
   ⟨3355, 3387, 256, 18, 3, 1⟩, ⟨3387, 3419, 256, 18, 3, 1⟩, ⟨3419, 3483, 256, 18, 5, 1⟩,
   ⟨3483, 3547, 256, 18, 4, 1⟩, ⟨3547, 3611, 256, 18, 4, 1⟩, ⟨3611, 3675, 256, 17, 4, 1⟩,
   ⟨3675, 3739, 256, 17, 4, 1⟩, ⟨3739, 3803, 256, 17, 3, 1⟩, ⟨3803, 3867, 256, 17, 3, 1⟩,
   ⟨3867, 3931, 256, 17, 3, 1⟩, ⟨3931, 3995, 256, 17, 3, 1⟩, ⟨3995, 4059, 256, 17, 3, 1⟩,
   ⟨4059, 4123, 256, 17, 3, 1⟩, ⟨4123, 4187, 256, 16, 3, 1⟩, ⟨4187, 4251, 256, 16, 3, 1⟩,
   ⟨4251, 4315, 256, 16, 3, 1⟩, ⟨4315, 4379, 256, 16, 3, 1⟩, ⟨4379, 4443, 256, 16, 3, 1⟩,
   ⟨4443, 4507, 256, 16, 3, 1⟩, ⟨4507, 4571, 256, 16, 3, 1⟩, ⟨4571, 4699, 256, 16, 4, 1⟩,
   ⟨4699, 4827, 256, 15, 4, 1⟩, ⟨4827, 4955, 256, 15, 3, 1⟩, ⟨4955, 5083, 256, 15, 3, 1⟩,
   ⟨5083, 5211, 256, 15, 3, 1⟩, ⟨5211, 5339, 256, 14, 3, 1⟩, ⟨5339, 5467, 256, 14, 3, 1⟩,
   ⟨5467, 5595, 256, 14, 3, 1⟩, ⟨5595, 5723, 256, 14, 3, 1⟩, ⟨5723, 5851, 256, 13, 3, 1⟩,
   ⟨5851, 5979, 256, 13, 3, 1⟩, ⟨5979, 6107, 256, 13, 3, 1⟩, ⟨6107, 6235, 256, 13, 3, 1⟩,
   ⟨6235, 6363, 256, 12, 3, 1⟩, ⟨6363, 6491, 256, 12, 3, 1⟩, ⟨6491, 6619, 256, 12, 3, 1⟩,
   ⟨6619, 6747, 256, 12, 3, 1⟩, ⟨6747, 6875, 256, 11, 2, 1⟩, ⟨6875, 7131, 256, 11, 4, 1⟩,
   ⟨7131, 7387, 256, 11, 3, 1⟩, ⟨7387, 7643, 256, 10, 3, 1⟩, ⟨7643, 7899, 256, 10, 3, 1⟩,
   ⟨7899, 8155, 256, 9, 3, 1⟩, ⟨8155, 8411, 256, 9, 3, 1⟩, ⟨8411, 8667, 256, 8, 3, 1⟩,
   ⟨8667, 8923, 256, 8, 3, 1⟩, ⟨8923, 9179, 256, 7, 3, 1⟩, ⟨9179, 9435, 256, 7, 3, 1⟩]
def pcp116_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨9435, 9691, 256, 6, 3, 1⟩, ⟨9691, 9947, 256, 6, 3, 1⟩, ⟨9947, 10203, 256, 5, 2, 1⟩,
   ⟨10203, 10459, 256, 5, 2, 1⟩, ⟨10459, 10715, 256, 4, 4, 0⟩, ⟨10715, 10971, 256, 4, 3, 0⟩,
   ⟨10971, 11227, 256, 3, 3, 0⟩, ⟨11227, 11483, 256, 3, 3, 0⟩, ⟨11483, 11739, 256, 2, 2, 0⟩,
   ⟨11739, 12251, 256, 2, 2, 1⟩, ⟨12251, 12288, 256, 1, 1, 0⟩]
def pcp116_ev4_s1_boxes : List EvenFastBox :=
  pcp116_ev4_s1_boxes_c0 ++ pcp116_ev4_s1_boxes_c1 ++ pcp116_ev4_s1_boxes_c2 ++
  pcp116_ev4_s1_boxes_c3 ++ pcp116_ev4_s1_boxes_c4
private theorem pcp116_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 12288 256
      1755 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 12288 256
      1350 256 (pcp116_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_59 <|
  hr
private theorem pcp116_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 12288 256
      2235 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 12288 256
      1755 256 (pcp116_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_119 <|
  hr
private theorem pcp116_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 12288 256
      2971 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 12288 256
      2235 256 (pcp116_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_179 <|
  hr
private theorem pcp116_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 12288 256
      9435 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 12288 256
      2971 256 (pcp116_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_239 <|
  hr
private theorem pcp116_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 12288 256
      9435 256 pcp116_ev4_s1_boxes_c4 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp116_ev4_s1_250 <|
  checkEvenSegFast_nil (by decide)
theorem pcp116_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp116_m11 pcp116_m12 pcp116_m22
      pcp116_m11Col pcp116_m12Col pcp116_m22Col
      pcp116_hsI pcp116_hσI pcp116_heI
      4 48 1 12288 256
      1350 256 pcp116_ev4_s1_boxes = true :=
  pcp116_ev4_s1_ok_s0 <|
  pcp116_ev4_s1_ok_s1 <|
  pcp116_ev4_s1_ok_s2 <|
  pcp116_ev4_s1_ok_s3 <|
  pcp116_ev4_s1_ok_last

theorem pcp116_ev4_s1 :
    OnRect 1018 1021 2505 2525 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp116_alpha 48 1 4
        1350 256 12288 256) :=
  pcp116_evenSeg 4 1350 256 (by decide) 12288 256 (by decide)
    pcp116_ev4_s1_boxes rfl pcp116_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
