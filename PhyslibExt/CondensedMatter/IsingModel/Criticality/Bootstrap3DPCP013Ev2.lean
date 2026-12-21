/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP013Core

/-!
# Parent Even Continuum Chunk 2 for `[103/200,517/1000]x[34/25,1093/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp013_ev4_s0_0 :
    pcp013_evBoxOk 4
      ⟨321, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_1 :
    pcp013_evBoxOk 4
      ⟨323, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_2 :
    pcp013_evBoxOk 4
      ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_3 :
    pcp013_evBoxOk 4
      ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_4 :
    pcp013_evBoxOk 4
      ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_5 :
    pcp013_evBoxOk 4
      ⟨331, 333, 64, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_6 :
    pcp013_evBoxOk 4
      ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_7 :
    pcp013_evBoxOk 4
      ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_8 :
    pcp013_evBoxOk 4
      ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_9 :
    pcp013_evBoxOk 4
      ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_10 :
    pcp013_evBoxOk 4
      ⟨337, 338, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_11 :
    pcp013_evBoxOk 4
      ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_12 :
    pcp013_evBoxOk 4
      ⟨678, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_13 :
    pcp013_evBoxOk 4
      ⟨679, 680, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_14 :
    pcp013_evBoxOk 4
      ⟨680, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_15 :
    pcp013_evBoxOk 4
      ⟨681, 682, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_16 :
    pcp013_evBoxOk 4
      ⟨682, 683, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_17 :
    pcp013_evBoxOk 4
      ⟨683, 684, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_18 :
    pcp013_evBoxOk 4
      ⟨1368, 1369, 256, 26, 8, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_19 :
    pcp013_evBoxOk 4
      ⟨1369, 1370, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_20 :
    pcp013_evBoxOk 4
      ⟨1370, 1371, 256, 26, 9, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s0_21 :
    pcp013_evBoxOk 4
      ⟨2742, 2743, 512, 26, 9, 2⟩ = true := by
  decide +kernel
def pcp013_ev4_s0_boxes : List EvenFastBox :=
  [⟨321, 323, 64, 22, 6, 1⟩, ⟨323, 325, 64, 22, 6, 1⟩, ⟨325, 327, 64, 22, 6, 1⟩,
   ⟨327, 329, 64, 22, 6, 1⟩, ⟨329, 331, 64, 22, 6, 1⟩, ⟨331, 333, 64, 22, 8, 2⟩,
   ⟨333, 334, 64, 22, 6, 1⟩, ⟨334, 335, 64, 22, 6, 1⟩, ⟨335, 336, 64, 22, 6, 1⟩,
   ⟨336, 337, 64, 22, 6, 1⟩, ⟨337, 338, 64, 22, 7, 1⟩, ⟨338, 339, 64, 22, 7, 1⟩,
   ⟨678, 679, 128, 22, 6, 1⟩, ⟨679, 680, 128, 22, 7, 1⟩, ⟨680, 681, 128, 22, 7, 1⟩,
   ⟨681, 682, 128, 22, 7, 1⟩, ⟨682, 683, 128, 22, 7, 2⟩, ⟨683, 684, 128, 22, 8, 2⟩,
   ⟨1368, 1369, 256, 26, 8, 1⟩, ⟨1369, 1370, 256, 26, 8, 2⟩, ⟨1370, 1371, 256, 26, 9, 2⟩,
   ⟨2742, 2743, 512, 26, 9, 2⟩]
theorem pcp013_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 2743 512 321 64 pcp013_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp013_ev4_s0 :
    OnRect 2060 2068 5440 5465 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 4
        321 64 2743 512) :=
  pcp013_evenSeg 4 321 64 (by decide) 2743 512 (by decide)
    pcp013_ev4_s0_boxes rfl pcp013_ev4_s0_ok

theorem pcp013_ev4_s1_0 :
    pcp013_evBoxOk 4
      ⟨2759, 2760, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_1 :
    pcp013_evBoxOk 4
      ⟨1380, 1381, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_2 :
    pcp013_evBoxOk 4
      ⟨1381, 1382, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_3 :
    pcp013_evBoxOk 4
      ⟨1382, 1383, 256, 26, 8, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_4 :
    pcp013_evBoxOk 4
      ⟨1383, 1385, 256, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_5 :
    pcp013_evBoxOk 4
      ⟨1385, 1387, 256, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_6 :
    pcp013_evBoxOk 4
      ⟨1387, 1389, 256, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_7 :
    pcp013_evBoxOk 4
      ⟨1389, 1391, 256, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_8 :
    pcp013_evBoxOk 4
      ⟨1391, 1393, 256, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_9 :
    pcp013_evBoxOk 4
      ⟨1393, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_10 :
    pcp013_evBoxOk 4
      ⟨1395, 1399, 256, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_11 :
    pcp013_evBoxOk 4
      ⟨1399, 1403, 256, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_12 :
    pcp013_evBoxOk 4
      ⟨1403, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_13 :
    pcp013_evBoxOk 4
      ⟨1407, 1411, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_14 :
    pcp013_evBoxOk 4
      ⟨1411, 1415, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_15 :
    pcp013_evBoxOk 4
      ⟨1415, 1419, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_16 :
    pcp013_evBoxOk 4
      ⟨1419, 1423, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_17 :
    pcp013_evBoxOk 4
      ⟨1423, 1427, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_18 :
    pcp013_evBoxOk 4
      ⟨1427, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_19 :
    pcp013_evBoxOk 4
      ⟨1431, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_20 :
    pcp013_evBoxOk 4
      ⟨1435, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_21 :
    pcp013_evBoxOk 4
      ⟨1439, 1447, 256, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_22 :
    pcp013_evBoxOk 4
      ⟨1447, 1455, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_23 :
    pcp013_evBoxOk 4
      ⟨1455, 1463, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_24 :
    pcp013_evBoxOk 4
      ⟨1463, 1471, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_25 :
    pcp013_evBoxOk 4
      ⟨1471, 1479, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_26 :
    pcp013_evBoxOk 4
      ⟨1479, 1487, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_27 :
    pcp013_evBoxOk 4
      ⟨1487, 1495, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_28 :
    pcp013_evBoxOk 4
      ⟨1495, 1503, 256, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_29 :
    pcp013_evBoxOk 4
      ⟨1503, 1511, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_30 :
    pcp013_evBoxOk 4
      ⟨1511, 1519, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_31 :
    pcp013_evBoxOk 4
      ⟨1519, 1527, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_32 :
    pcp013_evBoxOk 4
      ⟨1527, 1535, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_33 :
    pcp013_evBoxOk 4
      ⟨1535, 1543, 256, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_34 :
    pcp013_evBoxOk 4
      ⟨1543, 1551, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_35 :
    pcp013_evBoxOk 4
      ⟨1551, 1559, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_36 :
    pcp013_evBoxOk 4
      ⟨1559, 1567, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_37 :
    pcp013_evBoxOk 4
      ⟨1567, 1575, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_38 :
    pcp013_evBoxOk 4
      ⟨1575, 1583, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_39 :
    pcp013_evBoxOk 4
      ⟨1583, 1591, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_40 :
    pcp013_evBoxOk 4
      ⟨1591, 1599, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_41 :
    pcp013_evBoxOk 4
      ⟨1599, 1607, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_42 :
    pcp013_evBoxOk 4
      ⟨1607, 1615, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_43 :
    pcp013_evBoxOk 4
      ⟨1615, 1623, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_44 :
    pcp013_evBoxOk 4
      ⟨1623, 1631, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_45 :
    pcp013_evBoxOk 4
      ⟨1631, 1639, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_46 :
    pcp013_evBoxOk 4
      ⟨1639, 1647, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_47 :
    pcp013_evBoxOk 4
      ⟨1647, 1655, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_48 :
    pcp013_evBoxOk 4
      ⟨1655, 1663, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_49 :
    pcp013_evBoxOk 4
      ⟨1663, 1671, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_50 :
    pcp013_evBoxOk 4
      ⟨1671, 1679, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_51 :
    pcp013_evBoxOk 4
      ⟨1679, 1683, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_52 :
    pcp013_evBoxOk 4
      ⟨1683, 1687, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_53 :
    pcp013_evBoxOk 4
      ⟨1687, 1691, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_54 :
    pcp013_evBoxOk 4
      ⟨1691, 1695, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_55 :
    pcp013_evBoxOk 4
      ⟨1695, 1699, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_56 :
    pcp013_evBoxOk 4
      ⟨1699, 1703, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_57 :
    pcp013_evBoxOk 4
      ⟨1703, 1707, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_58 :
    pcp013_evBoxOk 4
      ⟨1707, 1711, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_59 :
    pcp013_evBoxOk 4
      ⟨1711, 1715, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_60 :
    pcp013_evBoxOk 4
      ⟨1715, 1719, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_61 :
    pcp013_evBoxOk 4
      ⟨1719, 1723, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_62 :
    pcp013_evBoxOk 4
      ⟨1723, 1727, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_63 :
    pcp013_evBoxOk 4
      ⟨1727, 1731, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_64 :
    pcp013_evBoxOk 4
      ⟨1731, 1735, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_65 :
    pcp013_evBoxOk 4
      ⟨1735, 1739, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_66 :
    pcp013_evBoxOk 4
      ⟨1739, 1743, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_67 :
    pcp013_evBoxOk 4
      ⟨1743, 1747, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_68 :
    pcp013_evBoxOk 4
      ⟨1747, 1751, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_69 :
    pcp013_evBoxOk 4
      ⟨1751, 1755, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_70 :
    pcp013_evBoxOk 4
      ⟨1755, 1759, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_71 :
    pcp013_evBoxOk 4
      ⟨1759, 1763, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_72 :
    pcp013_evBoxOk 4
      ⟨1763, 1765, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_73 :
    pcp013_evBoxOk 4
      ⟨1765, 1767, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_74 :
    pcp013_evBoxOk 4
      ⟨1767, 1769, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_75 :
    pcp013_evBoxOk 4
      ⟨1769, 1771, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_76 :
    pcp013_evBoxOk 4
      ⟨1771, 1773, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_77 :
    pcp013_evBoxOk 4
      ⟨1773, 1775, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_78 :
    pcp013_evBoxOk 4
      ⟨1775, 1777, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_79 :
    pcp013_evBoxOk 4
      ⟨1777, 1779, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_80 :
    pcp013_evBoxOk 4
      ⟨1779, 1781, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_81 :
    pcp013_evBoxOk 4
      ⟨1781, 1783, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_82 :
    pcp013_evBoxOk 4
      ⟨1783, 1785, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_83 :
    pcp013_evBoxOk 4
      ⟨1785, 1787, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_84 :
    pcp013_evBoxOk 4
      ⟨1787, 1789, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_85 :
    pcp013_evBoxOk 4
      ⟨1789, 1791, 256, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_86 :
    pcp013_evBoxOk 4
      ⟨1791, 1793, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_87 :
    pcp013_evBoxOk 4
      ⟨1793, 1795, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_88 :
    pcp013_evBoxOk 4
      ⟨1795, 1797, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_89 :
    pcp013_evBoxOk 4
      ⟨1797, 1799, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_90 :
    pcp013_evBoxOk 4
      ⟨1799, 1801, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_91 :
    pcp013_evBoxOk 4
      ⟨1801, 1803, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_92 :
    pcp013_evBoxOk 4
      ⟨1803, 1805, 256, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_93 :
    pcp013_evBoxOk 4
      ⟨1805, 1807, 256, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_94 :
    pcp013_evBoxOk 4
      ⟨1807, 1809, 256, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_95 :
    pcp013_evBoxOk 4
      ⟨1809, 1811, 256, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_96 :
    pcp013_evBoxOk 4
      ⟨1811, 1813, 256, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_97 :
    pcp013_evBoxOk 4
      ⟨1813, 1815, 256, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_98 :
    pcp013_evBoxOk 4
      ⟨1815, 1817, 256, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_99 :
    pcp013_evBoxOk 4
      ⟨1817, 1819, 256, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_100 :
    pcp013_evBoxOk 4
      ⟨1819, 1821, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_101 :
    pcp013_evBoxOk 4
      ⟨1821, 1823, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_102 :
    pcp013_evBoxOk 4
      ⟨1823, 1825, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_103 :
    pcp013_evBoxOk 4
      ⟨1825, 1827, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_104 :
    pcp013_evBoxOk 4
      ⟨1827, 1829, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_105 :
    pcp013_evBoxOk 4
      ⟨1829, 1831, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_106 :
    pcp013_evBoxOk 4
      ⟨1831, 1833, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_107 :
    pcp013_evBoxOk 4
      ⟨1833, 1835, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_108 :
    pcp013_evBoxOk 4
      ⟨1835, 1837, 256, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_109 :
    pcp013_evBoxOk 4
      ⟨1837, 1839, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_110 :
    pcp013_evBoxOk 4
      ⟨1839, 1841, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_111 :
    pcp013_evBoxOk 4
      ⟨1841, 1843, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_112 :
    pcp013_evBoxOk 4
      ⟨1843, 1845, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_113 :
    pcp013_evBoxOk 4
      ⟨1845, 1847, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_114 :
    pcp013_evBoxOk 4
      ⟨1847, 1849, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_115 :
    pcp013_evBoxOk 4
      ⟨1849, 1851, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_116 :
    pcp013_evBoxOk 4
      ⟨1851, 1853, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_117 :
    pcp013_evBoxOk 4
      ⟨1853, 1855, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_118 :
    pcp013_evBoxOk 4
      ⟨1855, 1857, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_119 :
    pcp013_evBoxOk 4
      ⟨1857, 1859, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_120 :
    pcp013_evBoxOk 4
      ⟨1859, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_121 :
    pcp013_evBoxOk 4
      ⟨1861, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_122 :
    pcp013_evBoxOk 4
      ⟨1863, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_123 :
    pcp013_evBoxOk 4
      ⟨1865, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_124 :
    pcp013_evBoxOk 4
      ⟨1867, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_125 :
    pcp013_evBoxOk 4
      ⟨1869, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_126 :
    pcp013_evBoxOk 4
      ⟨1871, 1875, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_127 :
    pcp013_evBoxOk 4
      ⟨1875, 1879, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_128 :
    pcp013_evBoxOk 4
      ⟨1879, 1883, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_129 :
    pcp013_evBoxOk 4
      ⟨1883, 1887, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_130 :
    pcp013_evBoxOk 4
      ⟨1887, 1891, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_131 :
    pcp013_evBoxOk 4
      ⟨1891, 1895, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_132 :
    pcp013_evBoxOk 4
      ⟨1895, 1899, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_133 :
    pcp013_evBoxOk 4
      ⟨1899, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_134 :
    pcp013_evBoxOk 4
      ⟨1903, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_135 :
    pcp013_evBoxOk 4
      ⟨1907, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_136 :
    pcp013_evBoxOk 4
      ⟨1911, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_137 :
    pcp013_evBoxOk 4
      ⟨1915, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_138 :
    pcp013_evBoxOk 4
      ⟨1919, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_139 :
    pcp013_evBoxOk 4
      ⟨1923, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_140 :
    pcp013_evBoxOk 4
      ⟨1927, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_141 :
    pcp013_evBoxOk 4
      ⟨1931, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_142 :
    pcp013_evBoxOk 4
      ⟨1935, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_143 :
    pcp013_evBoxOk 4
      ⟨1939, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_144 :
    pcp013_evBoxOk 4
      ⟨1943, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_145 :
    pcp013_evBoxOk 4
      ⟨1947, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_146 :
    pcp013_evBoxOk 4
      ⟨1951, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_147 :
    pcp013_evBoxOk 4
      ⟨1955, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_148 :
    pcp013_evBoxOk 4
      ⟨1959, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_149 :
    pcp013_evBoxOk 4
      ⟨1963, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_150 :
    pcp013_evBoxOk 4
      ⟨1967, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_151 :
    pcp013_evBoxOk 4
      ⟨1971, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_152 :
    pcp013_evBoxOk 4
      ⟨1975, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_153 :
    pcp013_evBoxOk 4
      ⟨1979, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_154 :
    pcp013_evBoxOk 4
      ⟨1983, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_155 :
    pcp013_evBoxOk 4
      ⟨1987, 1991, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_156 :
    pcp013_evBoxOk 4
      ⟨1991, 1995, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_157 :
    pcp013_evBoxOk 4
      ⟨1995, 1999, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_158 :
    pcp013_evBoxOk 4
      ⟨1999, 2003, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_159 :
    pcp013_evBoxOk 4
      ⟨2003, 2007, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_160 :
    pcp013_evBoxOk 4
      ⟨2007, 2011, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_161 :
    pcp013_evBoxOk 4
      ⟨2011, 2015, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_162 :
    pcp013_evBoxOk 4
      ⟨2015, 2019, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_163 :
    pcp013_evBoxOk 4
      ⟨2019, 2023, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_164 :
    pcp013_evBoxOk 4
      ⟨2023, 2027, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_165 :
    pcp013_evBoxOk 4
      ⟨2027, 2031, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_166 :
    pcp013_evBoxOk 4
      ⟨2031, 2035, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_167 :
    pcp013_evBoxOk 4
      ⟨2035, 2039, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_168 :
    pcp013_evBoxOk 4
      ⟨2039, 2043, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_169 :
    pcp013_evBoxOk 4
      ⟨2043, 2047, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_170 :
    pcp013_evBoxOk 4
      ⟨2047, 2051, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_171 :
    pcp013_evBoxOk 4
      ⟨2051, 2055, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_172 :
    pcp013_evBoxOk 4
      ⟨2055, 2059, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_173 :
    pcp013_evBoxOk 4
      ⟨2059, 2063, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_174 :
    pcp013_evBoxOk 4
      ⟨2063, 2067, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_175 :
    pcp013_evBoxOk 4
      ⟨2067, 2071, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_176 :
    pcp013_evBoxOk 4
      ⟨2071, 2075, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_177 :
    pcp013_evBoxOk 4
      ⟨2075, 2079, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_178 :
    pcp013_evBoxOk 4
      ⟨2079, 2083, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_179 :
    pcp013_evBoxOk 4
      ⟨2083, 2087, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_180 :
    pcp013_evBoxOk 4
      ⟨2087, 2091, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_181 :
    pcp013_evBoxOk 4
      ⟨2091, 2095, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_182 :
    pcp013_evBoxOk 4
      ⟨2095, 2099, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_183 :
    pcp013_evBoxOk 4
      ⟨2099, 2103, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_184 :
    pcp013_evBoxOk 4
      ⟨2103, 2107, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_185 :
    pcp013_evBoxOk 4
      ⟨2107, 2111, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_186 :
    pcp013_evBoxOk 4
      ⟨2111, 2115, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_187 :
    pcp013_evBoxOk 4
      ⟨2115, 2119, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_188 :
    pcp013_evBoxOk 4
      ⟨2119, 2123, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_189 :
    pcp013_evBoxOk 4
      ⟨2123, 2127, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_190 :
    pcp013_evBoxOk 4
      ⟨2127, 2131, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_191 :
    pcp013_evBoxOk 4
      ⟨2131, 2135, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_192 :
    pcp013_evBoxOk 4
      ⟨2135, 2139, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_193 :
    pcp013_evBoxOk 4
      ⟨2139, 2143, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_194 :
    pcp013_evBoxOk 4
      ⟨2143, 2147, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_195 :
    pcp013_evBoxOk 4
      ⟨2147, 2151, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_196 :
    pcp013_evBoxOk 4
      ⟨2151, 2155, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_197 :
    pcp013_evBoxOk 4
      ⟨2155, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_198 :
    pcp013_evBoxOk 4
      ⟨2159, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_199 :
    pcp013_evBoxOk 4
      ⟨2163, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_200 :
    pcp013_evBoxOk 4
      ⟨2167, 2171, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_201 :
    pcp013_evBoxOk 4
      ⟨2171, 2175, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_202 :
    pcp013_evBoxOk 4
      ⟨2175, 2179, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_203 :
    pcp013_evBoxOk 4
      ⟨2179, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_204 :
    pcp013_evBoxOk 4
      ⟨2183, 2187, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_205 :
    pcp013_evBoxOk 4
      ⟨2187, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_206 :
    pcp013_evBoxOk 4
      ⟨2191, 2195, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_207 :
    pcp013_evBoxOk 4
      ⟨2195, 2199, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_208 :
    pcp013_evBoxOk 4
      ⟨2199, 2203, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_209 :
    pcp013_evBoxOk 4
      ⟨2203, 2207, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_210 :
    pcp013_evBoxOk 4
      ⟨2207, 2211, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_211 :
    pcp013_evBoxOk 4
      ⟨2211, 2215, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_212 :
    pcp013_evBoxOk 4
      ⟨2215, 2219, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_213 :
    pcp013_evBoxOk 4
      ⟨2219, 2223, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_214 :
    pcp013_evBoxOk 4
      ⟨2223, 2227, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_215 :
    pcp013_evBoxOk 4
      ⟨2227, 2231, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_216 :
    pcp013_evBoxOk 4
      ⟨2231, 2235, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_217 :
    pcp013_evBoxOk 4
      ⟨2235, 2239, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_218 :
    pcp013_evBoxOk 4
      ⟨2239, 2243, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_219 :
    pcp013_evBoxOk 4
      ⟨2243, 2247, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_220 :
    pcp013_evBoxOk 4
      ⟨2247, 2251, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_221 :
    pcp013_evBoxOk 4
      ⟨2251, 2255, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_222 :
    pcp013_evBoxOk 4
      ⟨2255, 2259, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_223 :
    pcp013_evBoxOk 4
      ⟨2259, 2263, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_224 :
    pcp013_evBoxOk 4
      ⟨2263, 2267, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_225 :
    pcp013_evBoxOk 4
      ⟨2267, 2271, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_226 :
    pcp013_evBoxOk 4
      ⟨2271, 2275, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_227 :
    pcp013_evBoxOk 4
      ⟨2275, 2279, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_228 :
    pcp013_evBoxOk 4
      ⟨2279, 2283, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_229 :
    pcp013_evBoxOk 4
      ⟨2283, 2287, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_230 :
    pcp013_evBoxOk 4
      ⟨2287, 2291, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_231 :
    pcp013_evBoxOk 4
      ⟨2291, 2295, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_232 :
    pcp013_evBoxOk 4
      ⟨2295, 2299, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_233 :
    pcp013_evBoxOk 4
      ⟨2299, 2303, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_234 :
    pcp013_evBoxOk 4
      ⟨2303, 2307, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_235 :
    pcp013_evBoxOk 4
      ⟨2307, 2311, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_236 :
    pcp013_evBoxOk 4
      ⟨2311, 2315, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_237 :
    pcp013_evBoxOk 4
      ⟨2315, 2319, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_238 :
    pcp013_evBoxOk 4
      ⟨2319, 2323, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_239 :
    pcp013_evBoxOk 4
      ⟨2323, 2327, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_240 :
    pcp013_evBoxOk 4
      ⟨2327, 2331, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_241 :
    pcp013_evBoxOk 4
      ⟨2331, 2335, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_242 :
    pcp013_evBoxOk 4
      ⟨2335, 2339, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_243 :
    pcp013_evBoxOk 4
      ⟨2339, 2343, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_244 :
    pcp013_evBoxOk 4
      ⟨2343, 2347, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_245 :
    pcp013_evBoxOk 4
      ⟨2347, 2351, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_246 :
    pcp013_evBoxOk 4
      ⟨2351, 2355, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_247 :
    pcp013_evBoxOk 4
      ⟨2355, 2359, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_248 :
    pcp013_evBoxOk 4
      ⟨2359, 2363, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_249 :
    pcp013_evBoxOk 4
      ⟨2363, 2367, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_250 :
    pcp013_evBoxOk 4
      ⟨2367, 2371, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_251 :
    pcp013_evBoxOk 4
      ⟨2371, 2375, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_252 :
    pcp013_evBoxOk 4
      ⟨2375, 2379, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_253 :
    pcp013_evBoxOk 4
      ⟨2379, 2383, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_254 :
    pcp013_evBoxOk 4
      ⟨2383, 2387, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_255 :
    pcp013_evBoxOk 4
      ⟨2387, 2391, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_256 :
    pcp013_evBoxOk 4
      ⟨2391, 2395, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_257 :
    pcp013_evBoxOk 4
      ⟨2395, 2399, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_258 :
    pcp013_evBoxOk 4
      ⟨2399, 2403, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_259 :
    pcp013_evBoxOk 4
      ⟨2403, 2407, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_260 :
    pcp013_evBoxOk 4
      ⟨2407, 2411, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_261 :
    pcp013_evBoxOk 4
      ⟨2411, 2415, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_262 :
    pcp013_evBoxOk 4
      ⟨2415, 2419, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_263 :
    pcp013_evBoxOk 4
      ⟨2419, 2423, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_264 :
    pcp013_evBoxOk 4
      ⟨2423, 2427, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_265 :
    pcp013_evBoxOk 4
      ⟨2427, 2431, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_266 :
    pcp013_evBoxOk 4
      ⟨2431, 2435, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_267 :
    pcp013_evBoxOk 4
      ⟨2435, 2439, 256, 20, 8, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_268 :
    pcp013_evBoxOk 4
      ⟨2439, 2443, 256, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_269 :
    pcp013_evBoxOk 4
      ⟨2443, 2447, 256, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_270 :
    pcp013_evBoxOk 4
      ⟨2447, 2451, 256, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_271 :
    pcp013_evBoxOk 4
      ⟨2451, 2455, 256, 20, 9, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_272 :
    pcp013_evBoxOk 4
      ⟨2455, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_273 :
    pcp013_evBoxOk 4
      ⟨2457, 2459, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_274 :
    pcp013_evBoxOk 4
      ⟨2459, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_275 :
    pcp013_evBoxOk 4
      ⟨2461, 2463, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_276 :
    pcp013_evBoxOk 4
      ⟨2463, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_277 :
    pcp013_evBoxOk 4
      ⟨2465, 2467, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_278 :
    pcp013_evBoxOk 4
      ⟨2467, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_279 :
    pcp013_evBoxOk 4
      ⟨2469, 2471, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_280 :
    pcp013_evBoxOk 4
      ⟨2471, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_281 :
    pcp013_evBoxOk 4
      ⟨2473, 2475, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_282 :
    pcp013_evBoxOk 4
      ⟨2475, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_283 :
    pcp013_evBoxOk 4
      ⟨2477, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_284 :
    pcp013_evBoxOk 4
      ⟨2479, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_285 :
    pcp013_evBoxOk 4
      ⟨2481, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_286 :
    pcp013_evBoxOk 4
      ⟨2483, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_287 :
    pcp013_evBoxOk 4
      ⟨2485, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_288 :
    pcp013_evBoxOk 4
      ⟨2487, 2489, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_289 :
    pcp013_evBoxOk 4
      ⟨2489, 2491, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_290 :
    pcp013_evBoxOk 4
      ⟨2491, 2493, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_291 :
    pcp013_evBoxOk 4
      ⟨2493, 2495, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_292 :
    pcp013_evBoxOk 4
      ⟨2495, 2497, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_293 :
    pcp013_evBoxOk 4
      ⟨2497, 2499, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_294 :
    pcp013_evBoxOk 4
      ⟨2499, 2501, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_295 :
    pcp013_evBoxOk 4
      ⟨2501, 2503, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_296 :
    pcp013_evBoxOk 4
      ⟨2503, 2505, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_297 :
    pcp013_evBoxOk 4
      ⟨2505, 2507, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_298 :
    pcp013_evBoxOk 4
      ⟨2507, 2509, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_299 :
    pcp013_evBoxOk 4
      ⟨2509, 2511, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_300 :
    pcp013_evBoxOk 4
      ⟨2511, 2513, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_301 :
    pcp013_evBoxOk 4
      ⟨2513, 2515, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_302 :
    pcp013_evBoxOk 4
      ⟨2515, 2517, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_303 :
    pcp013_evBoxOk 4
      ⟨2517, 2519, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_304 :
    pcp013_evBoxOk 4
      ⟨2519, 2521, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_305 :
    pcp013_evBoxOk 4
      ⟨2521, 2523, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_306 :
    pcp013_evBoxOk 4
      ⟨2523, 2525, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_307 :
    pcp013_evBoxOk 4
      ⟨2525, 2527, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_308 :
    pcp013_evBoxOk 4
      ⟨2527, 2529, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_309 :
    pcp013_evBoxOk 4
      ⟨2529, 2531, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_310 :
    pcp013_evBoxOk 4
      ⟨2531, 2533, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_311 :
    pcp013_evBoxOk 4
      ⟨2533, 2535, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_312 :
    pcp013_evBoxOk 4
      ⟨2535, 2537, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_313 :
    pcp013_evBoxOk 4
      ⟨2537, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_314 :
    pcp013_evBoxOk 4
      ⟨2539, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_315 :
    pcp013_evBoxOk 4
      ⟨2541, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_316 :
    pcp013_evBoxOk 4
      ⟨2543, 2545, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_317 :
    pcp013_evBoxOk 4
      ⟨2545, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_318 :
    pcp013_evBoxOk 4
      ⟨2547, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_319 :
    pcp013_evBoxOk 4
      ⟨2549, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_320 :
    pcp013_evBoxOk 4
      ⟨2551, 2553, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_321 :
    pcp013_evBoxOk 4
      ⟨2553, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_322 :
    pcp013_evBoxOk 4
      ⟨2555, 2557, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_323 :
    pcp013_evBoxOk 4
      ⟨2557, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_324 :
    pcp013_evBoxOk 4
      ⟨2559, 2561, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_325 :
    pcp013_evBoxOk 4
      ⟨2561, 2563, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_326 :
    pcp013_evBoxOk 4
      ⟨2563, 2565, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_327 :
    pcp013_evBoxOk 4
      ⟨2565, 2567, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_328 :
    pcp013_evBoxOk 4
      ⟨2567, 2571, 256, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_329 :
    pcp013_evBoxOk 4
      ⟨2571, 2575, 256, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_330 :
    pcp013_evBoxOk 4
      ⟨2575, 2579, 256, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_331 :
    pcp013_evBoxOk 4
      ⟨2579, 2583, 256, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_332 :
    pcp013_evBoxOk 4
      ⟨2583, 2587, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_333 :
    pcp013_evBoxOk 4
      ⟨2587, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_334 :
    pcp013_evBoxOk 4
      ⟨2591, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_335 :
    pcp013_evBoxOk 4
      ⟨2595, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_336 :
    pcp013_evBoxOk 4
      ⟨2599, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_337 :
    pcp013_evBoxOk 4
      ⟨2603, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_338 :
    pcp013_evBoxOk 4
      ⟨2607, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_339 :
    pcp013_evBoxOk 4
      ⟨2611, 2615, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_340 :
    pcp013_evBoxOk 4
      ⟨2615, 2619, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_341 :
    pcp013_evBoxOk 4
      ⟨2619, 2623, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_342 :
    pcp013_evBoxOk 4
      ⟨2623, 2627, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_343 :
    pcp013_evBoxOk 4
      ⟨2627, 2631, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_344 :
    pcp013_evBoxOk 4
      ⟨2631, 2635, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_345 :
    pcp013_evBoxOk 4
      ⟨2635, 2639, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_346 :
    pcp013_evBoxOk 4
      ⟨2639, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_347 :
    pcp013_evBoxOk 4
      ⟨2643, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_348 :
    pcp013_evBoxOk 4
      ⟨2647, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_349 :
    pcp013_evBoxOk 4
      ⟨2651, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_350 :
    pcp013_evBoxOk 4
      ⟨2655, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_351 :
    pcp013_evBoxOk 4
      ⟨2659, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_352 :
    pcp013_evBoxOk 4
      ⟨2663, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_353 :
    pcp013_evBoxOk 4
      ⟨2667, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_354 :
    pcp013_evBoxOk 4
      ⟨2671, 2679, 256, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_355 :
    pcp013_evBoxOk 4
      ⟨2679, 2687, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_356 :
    pcp013_evBoxOk 4
      ⟨2687, 2695, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_357 :
    pcp013_evBoxOk 4
      ⟨2695, 2703, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_358 :
    pcp013_evBoxOk 4
      ⟨2703, 2711, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_359 :
    pcp013_evBoxOk 4
      ⟨2711, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_360 :
    pcp013_evBoxOk 4
      ⟨2719, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_361 :
    pcp013_evBoxOk 4
      ⟨2727, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_362 :
    pcp013_evBoxOk 4
      ⟨2735, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_363 :
    pcp013_evBoxOk 4
      ⟨2743, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_364 :
    pcp013_evBoxOk 4
      ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_365 :
    pcp013_evBoxOk 4
      ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_366 :
    pcp013_evBoxOk 4
      ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_367 :
    pcp013_evBoxOk 4
      ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_368 :
    pcp013_evBoxOk 4
      ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_369 :
    pcp013_evBoxOk 4
      ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_370 :
    pcp013_evBoxOk 4
      ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_371 :
    pcp013_evBoxOk 4
      ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_372 :
    pcp013_evBoxOk 4
      ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_373 :
    pcp013_evBoxOk 4
      ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_374 :
    pcp013_evBoxOk 4
      ⟨2831, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_375 :
    pcp013_evBoxOk 4
      ⟨2839, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_376 :
    pcp013_evBoxOk 4
      ⟨2847, 2855, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_377 :
    pcp013_evBoxOk 4
      ⟨2855, 2863, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_378 :
    pcp013_evBoxOk 4
      ⟨2863, 2871, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_379 :
    pcp013_evBoxOk 4
      ⟨2871, 2887, 256, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_380 :
    pcp013_evBoxOk 4
      ⟨2887, 2903, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_381 :
    pcp013_evBoxOk 4
      ⟨2903, 2919, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_382 :
    pcp013_evBoxOk 4
      ⟨2919, 2935, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_383 :
    pcp013_evBoxOk 4
      ⟨2935, 2951, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_384 :
    pcp013_evBoxOk 4
      ⟨2951, 2967, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_385 :
    pcp013_evBoxOk 4
      ⟨2967, 2983, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_386 :
    pcp013_evBoxOk 4
      ⟨2983, 2999, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_387 :
    pcp013_evBoxOk 4
      ⟨2999, 3015, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_388 :
    pcp013_evBoxOk 4
      ⟨3015, 3031, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_389 :
    pcp013_evBoxOk 4
      ⟨3031, 3047, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_390 :
    pcp013_evBoxOk 4
      ⟨3047, 3063, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_391 :
    pcp013_evBoxOk 4
      ⟨3063, 3079, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_392 :
    pcp013_evBoxOk 4
      ⟨3079, 3095, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_393 :
    pcp013_evBoxOk 4
      ⟨3095, 3111, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_394 :
    pcp013_evBoxOk 4
      ⟨3111, 3127, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_395 :
    pcp013_evBoxOk 4
      ⟨3127, 3143, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_396 :
    pcp013_evBoxOk 4
      ⟨3143, 3159, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_397 :
    pcp013_evBoxOk 4
      ⟨3159, 3175, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_398 :
    pcp013_evBoxOk 4
      ⟨3175, 3191, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_399 :
    pcp013_evBoxOk 4
      ⟨3191, 3207, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_400 :
    pcp013_evBoxOk 4
      ⟨3207, 3223, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_401 :
    pcp013_evBoxOk 4
      ⟨3223, 3239, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_402 :
    pcp013_evBoxOk 4
      ⟨3239, 3255, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_403 :
    pcp013_evBoxOk 4
      ⟨3255, 3271, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_404 :
    pcp013_evBoxOk 4
      ⟨3271, 3303, 256, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_405 :
    pcp013_evBoxOk 4
      ⟨3303, 3335, 256, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_406 :
    pcp013_evBoxOk 4
      ⟨3335, 3367, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_407 :
    pcp013_evBoxOk 4
      ⟨3367, 3399, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_408 :
    pcp013_evBoxOk 4
      ⟨3399, 3431, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_409 :
    pcp013_evBoxOk 4
      ⟨3431, 3463, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_410 :
    pcp013_evBoxOk 4
      ⟨3463, 3495, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_411 :
    pcp013_evBoxOk 4
      ⟨3495, 3527, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_412 :
    pcp013_evBoxOk 4
      ⟨3527, 3559, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_413 :
    pcp013_evBoxOk 4
      ⟨3559, 3591, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_414 :
    pcp013_evBoxOk 4
      ⟨3591, 3623, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_415 :
    pcp013_evBoxOk 4
      ⟨3623, 3655, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_416 :
    pcp013_evBoxOk 4
      ⟨3655, 3687, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_417 :
    pcp013_evBoxOk 4
      ⟨3687, 3719, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_418 :
    pcp013_evBoxOk 4
      ⟨3719, 3751, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_419 :
    pcp013_evBoxOk 4
      ⟨3751, 3783, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_420 :
    pcp013_evBoxOk 4
      ⟨3783, 3815, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_421 :
    pcp013_evBoxOk 4
      ⟨3815, 3847, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_422 :
    pcp013_evBoxOk 4
      ⟨3847, 3879, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_423 :
    pcp013_evBoxOk 4
      ⟨3879, 3911, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_424 :
    pcp013_evBoxOk 4
      ⟨3911, 3943, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_425 :
    pcp013_evBoxOk 4
      ⟨3943, 3975, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_426 :
    pcp013_evBoxOk 4
      ⟨3975, 4007, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_427 :
    pcp013_evBoxOk 4
      ⟨4007, 4071, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_428 :
    pcp013_evBoxOk 4
      ⟨4071, 4135, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_429 :
    pcp013_evBoxOk 4
      ⟨4135, 4199, 256, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_430 :
    pcp013_evBoxOk 4
      ⟨4199, 4263, 256, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_431 :
    pcp013_evBoxOk 4
      ⟨4263, 4327, 256, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_432 :
    pcp013_evBoxOk 4
      ⟨4327, 4391, 256, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_433 :
    pcp013_evBoxOk 4
      ⟨4391, 4455, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_434 :
    pcp013_evBoxOk 4
      ⟨4455, 4519, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_435 :
    pcp013_evBoxOk 4
      ⟨4519, 4583, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_436 :
    pcp013_evBoxOk 4
      ⟨4583, 4647, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_437 :
    pcp013_evBoxOk 4
      ⟨4647, 4711, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_438 :
    pcp013_evBoxOk 4
      ⟨4711, 4775, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_439 :
    pcp013_evBoxOk 4
      ⟨4775, 4839, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_440 :
    pcp013_evBoxOk 4
      ⟨4839, 4903, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_441 :
    pcp013_evBoxOk 4
      ⟨4903, 4967, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_442 :
    pcp013_evBoxOk 4
      ⟨4967, 5031, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_443 :
    pcp013_evBoxOk 4
      ⟨5031, 5095, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_444 :
    pcp013_evBoxOk 4
      ⟨5095, 5159, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_445 :
    pcp013_evBoxOk 4
      ⟨5159, 5223, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_446 :
    pcp013_evBoxOk 4
      ⟨5223, 5287, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_447 :
    pcp013_evBoxOk 4
      ⟨5287, 5351, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_448 :
    pcp013_evBoxOk 4
      ⟨5351, 5479, 256, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_449 :
    pcp013_evBoxOk 4
      ⟨5479, 5607, 256, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_450 :
    pcp013_evBoxOk 4
      ⟨5607, 5735, 256, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_451 :
    pcp013_evBoxOk 4
      ⟨5735, 5863, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_452 :
    pcp013_evBoxOk 4
      ⟨5863, 5991, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_453 :
    pcp013_evBoxOk 4
      ⟨5991, 6119, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_454 :
    pcp013_evBoxOk 4
      ⟨6119, 6247, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_455 :
    pcp013_evBoxOk 4
      ⟨6247, 6375, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_456 :
    pcp013_evBoxOk 4
      ⟨6375, 6503, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_457 :
    pcp013_evBoxOk 4
      ⟨6503, 6631, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_458 :
    pcp013_evBoxOk 4
      ⟨6631, 6759, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_459 :
    pcp013_evBoxOk 4
      ⟨6759, 6887, 256, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_460 :
    pcp013_evBoxOk 4
      ⟨6887, 7015, 256, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_461 :
    pcp013_evBoxOk 4
      ⟨7015, 7143, 256, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_462 :
    pcp013_evBoxOk 4
      ⟨7143, 7271, 256, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_463 :
    pcp013_evBoxOk 4
      ⟨7271, 7399, 256, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_464 :
    pcp013_evBoxOk 4
      ⟨7399, 7527, 256, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_465 :
    pcp013_evBoxOk 4
      ⟨7527, 7655, 256, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_466 :
    pcp013_evBoxOk 4
      ⟨7655, 7783, 256, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_467 :
    pcp013_evBoxOk 4
      ⟨7783, 7911, 256, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_468 :
    pcp013_evBoxOk 4
      ⟨7911, 8039, 256, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_469 :
    pcp013_evBoxOk 4
      ⟨8039, 8295, 256, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_470 :
    pcp013_evBoxOk 4
      ⟨8295, 8551, 256, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_471 :
    pcp013_evBoxOk 4
      ⟨8551, 8807, 256, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_472 :
    pcp013_evBoxOk 4
      ⟨8807, 9063, 256, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_473 :
    pcp013_evBoxOk 4
      ⟨9063, 9319, 256, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_474 :
    pcp013_evBoxOk 4
      ⟨9319, 9575, 256, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_475 :
    pcp013_evBoxOk 4
      ⟨9575, 9831, 256, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_476 :
    pcp013_evBoxOk 4
      ⟨9831, 10087, 256, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_477 :
    pcp013_evBoxOk 4
      ⟨10087, 10343, 256, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_478 :
    pcp013_evBoxOk 4
      ⟨10343, 10599, 256, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_479 :
    pcp013_evBoxOk 4
      ⟨10599, 10855, 256, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_480 :
    pcp013_evBoxOk 4
      ⟨10855, 11111, 256, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_481 :
    pcp013_evBoxOk 4
      ⟨11111, 11367, 256, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_482 :
    pcp013_evBoxOk 4
      ⟨11367, 11623, 256, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_483 :
    pcp013_evBoxOk 4
      ⟨11623, 11879, 256, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp013_ev4_s1_484 :
    pcp013_evBoxOk 4
      ⟨11879, 12288, 256, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp013_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨2759, 2760, 512, 26, 8, 2⟩, ⟨1380, 1381, 256, 26, 8, 2⟩, ⟨1381, 1382, 256, 26, 7, 2⟩,
   ⟨1382, 1383, 256, 26, 8, 1⟩, ⟨1383, 1385, 256, 22, 8, 2⟩, ⟨1385, 1387, 256, 22, 7, 2⟩,
   ⟨1387, 1389, 256, 22, 7, 1⟩, ⟨1389, 1391, 256, 22, 7, 1⟩, ⟨1391, 1393, 256, 22, 7, 1⟩,
   ⟨1393, 1395, 256, 22, 6, 1⟩, ⟨1395, 1399, 256, 22, 7, 2⟩, ⟨1399, 1403, 256, 22, 7, 1⟩,
   ⟨1403, 1407, 256, 22, 6, 1⟩, ⟨1407, 1411, 256, 22, 6, 1⟩, ⟨1411, 1415, 256, 22, 6, 1⟩,
   ⟨1415, 1419, 256, 22, 6, 1⟩, ⟨1419, 1423, 256, 22, 6, 1⟩, ⟨1423, 1427, 256, 22, 6, 1⟩,
   ⟨1427, 1431, 256, 22, 6, 1⟩, ⟨1431, 1435, 256, 22, 6, 1⟩, ⟨1435, 1439, 256, 22, 6, 1⟩,
   ⟨1439, 1447, 256, 22, 7, 1⟩, ⟨1447, 1455, 256, 22, 6, 1⟩, ⟨1455, 1463, 256, 22, 6, 1⟩,
   ⟨1463, 1471, 256, 22, 6, 1⟩, ⟨1471, 1479, 256, 22, 6, 1⟩, ⟨1479, 1487, 256, 22, 6, 1⟩,
   ⟨1487, 1495, 256, 22, 6, 1⟩, ⟨1495, 1503, 256, 22, 6, 1⟩, ⟨1503, 1511, 256, 22, 5, 1⟩,
   ⟨1511, 1519, 256, 22, 5, 1⟩, ⟨1519, 1527, 256, 22, 5, 1⟩, ⟨1527, 1535, 256, 22, 5, 1⟩,
   ⟨1535, 1543, 256, 22, 5, 1⟩, ⟨1543, 1551, 256, 21, 5, 1⟩, ⟨1551, 1559, 256, 21, 5, 1⟩,
   ⟨1559, 1567, 256, 21, 5, 1⟩, ⟨1567, 1575, 256, 21, 5, 1⟩, ⟨1575, 1583, 256, 21, 5, 1⟩,
   ⟨1583, 1591, 256, 21, 6, 1⟩, ⟨1591, 1599, 256, 21, 6, 1⟩, ⟨1599, 1607, 256, 21, 6, 1⟩,
   ⟨1607, 1615, 256, 21, 6, 1⟩, ⟨1615, 1623, 256, 21, 6, 1⟩, ⟨1623, 1631, 256, 21, 6, 1⟩,
   ⟨1631, 1639, 256, 21, 6, 1⟩, ⟨1639, 1647, 256, 21, 6, 1⟩, ⟨1647, 1655, 256, 21, 6, 1⟩,
   ⟨1655, 1663, 256, 21, 6, 1⟩, ⟨1663, 1671, 256, 21, 7, 1⟩, ⟨1671, 1679, 256, 21, 7, 2⟩,
   ⟨1679, 1683, 256, 21, 6, 1⟩, ⟨1683, 1687, 256, 21, 6, 1⟩, ⟨1687, 1691, 256, 21, 6, 1⟩,
   ⟨1691, 1695, 256, 21, 6, 1⟩, ⟨1695, 1699, 256, 21, 6, 1⟩, ⟨1699, 1703, 256, 21, 6, 1⟩,
   ⟨1703, 1707, 256, 21, 6, 1⟩, ⟨1707, 1711, 256, 21, 6, 1⟩, ⟨1711, 1715, 256, 21, 6, 1⟩]
def pcp013_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨1715, 1719, 256, 21, 6, 1⟩, ⟨1719, 1723, 256, 21, 6, 1⟩, ⟨1723, 1727, 256, 21, 6, 1⟩,
   ⟨1727, 1731, 256, 21, 6, 1⟩, ⟨1731, 1735, 256, 21, 6, 1⟩, ⟨1735, 1739, 256, 21, 6, 1⟩,
   ⟨1739, 1743, 256, 21, 6, 1⟩, ⟨1743, 1747, 256, 21, 7, 1⟩, ⟨1747, 1751, 256, 21, 7, 1⟩,
   ⟨1751, 1755, 256, 21, 7, 1⟩, ⟨1755, 1759, 256, 21, 7, 2⟩, ⟨1759, 1763, 256, 21, 7, 2⟩,
   ⟨1763, 1765, 256, 21, 6, 1⟩, ⟨1765, 1767, 256, 21, 6, 1⟩, ⟨1767, 1769, 256, 21, 6, 1⟩,
   ⟨1769, 1771, 256, 21, 7, 1⟩, ⟨1771, 1773, 256, 21, 7, 1⟩, ⟨1773, 1775, 256, 21, 7, 1⟩,
   ⟨1775, 1777, 256, 21, 7, 1⟩, ⟨1777, 1779, 256, 21, 7, 1⟩, ⟨1779, 1781, 256, 21, 7, 1⟩,
   ⟨1781, 1783, 256, 21, 7, 1⟩, ⟨1783, 1785, 256, 21, 7, 1⟩, ⟨1785, 1787, 256, 21, 7, 1⟩,
   ⟨1787, 1789, 256, 21, 7, 1⟩, ⟨1789, 1791, 256, 21, 8, 1⟩, ⟨1791, 1793, 256, 21, 7, 2⟩,
   ⟨1793, 1795, 256, 21, 7, 2⟩, ⟨1795, 1797, 256, 21, 7, 2⟩, ⟨1797, 1799, 256, 21, 7, 2⟩,
   ⟨1799, 1801, 256, 21, 7, 2⟩, ⟨1801, 1803, 256, 21, 7, 2⟩, ⟨1803, 1805, 256, 21, 8, 2⟩,
   ⟨1805, 1807, 256, 21, 8, 2⟩, ⟨1807, 1809, 256, 21, 8, 2⟩, ⟨1809, 1811, 256, 21, 8, 2⟩,
   ⟨1811, 1813, 256, 21, 8, 2⟩, ⟨1813, 1815, 256, 21, 8, 2⟩, ⟨1815, 1817, 256, 21, 8, 2⟩,
   ⟨1817, 1819, 256, 21, 8, 2⟩, ⟨1819, 1821, 256, 21, 7, 2⟩, ⟨1821, 1823, 256, 21, 7, 2⟩,
   ⟨1823, 1825, 256, 21, 7, 2⟩, ⟨1825, 1827, 256, 21, 7, 2⟩, ⟨1827, 1829, 256, 21, 7, 2⟩,
   ⟨1829, 1831, 256, 21, 7, 2⟩, ⟨1831, 1833, 256, 21, 7, 2⟩, ⟨1833, 1835, 256, 21, 7, 2⟩,
   ⟨1835, 1837, 256, 21, 8, 1⟩, ⟨1837, 1839, 256, 21, 7, 1⟩, ⟨1839, 1841, 256, 21, 7, 1⟩,
   ⟨1841, 1843, 256, 21, 7, 1⟩, ⟨1843, 1845, 256, 21, 7, 1⟩, ⟨1845, 1847, 256, 21, 7, 1⟩,
   ⟨1847, 1849, 256, 21, 7, 1⟩, ⟨1849, 1851, 256, 21, 7, 1⟩, ⟨1851, 1853, 256, 21, 7, 1⟩,
   ⟨1853, 1855, 256, 21, 7, 1⟩, ⟨1855, 1857, 256, 21, 7, 1⟩, ⟨1857, 1859, 256, 21, 7, 1⟩]
def pcp013_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨1859, 1861, 256, 21, 6, 1⟩, ⟨1861, 1863, 256, 21, 6, 1⟩, ⟨1863, 1865, 256, 21, 6, 1⟩,
   ⟨1865, 1867, 256, 21, 6, 1⟩, ⟨1867, 1869, 256, 21, 6, 1⟩, ⟨1869, 1871, 256, 21, 6, 1⟩,
   ⟨1871, 1875, 256, 21, 7, 2⟩, ⟨1875, 1879, 256, 21, 7, 2⟩, ⟨1879, 1883, 256, 21, 7, 2⟩,
   ⟨1883, 1887, 256, 21, 7, 1⟩, ⟨1887, 1891, 256, 21, 7, 1⟩, ⟨1891, 1895, 256, 21, 7, 1⟩,
   ⟨1895, 1899, 256, 21, 7, 1⟩, ⟨1899, 1903, 256, 21, 6, 1⟩, ⟨1903, 1907, 256, 21, 6, 1⟩,
   ⟨1907, 1911, 256, 21, 6, 1⟩, ⟨1911, 1915, 256, 21, 6, 1⟩, ⟨1915, 1919, 256, 21, 6, 1⟩,
   ⟨1919, 1923, 256, 21, 6, 1⟩, ⟨1923, 1927, 256, 21, 6, 1⟩, ⟨1927, 1931, 256, 21, 6, 1⟩,
   ⟨1931, 1935, 256, 21, 6, 1⟩, ⟨1935, 1939, 256, 21, 6, 1⟩, ⟨1939, 1943, 256, 21, 6, 1⟩,
   ⟨1943, 1947, 256, 21, 6, 1⟩, ⟨1947, 1951, 256, 21, 6, 1⟩, ⟨1951, 1955, 256, 21, 6, 1⟩,
   ⟨1955, 1959, 256, 21, 6, 1⟩, ⟨1959, 1963, 256, 21, 6, 1⟩, ⟨1963, 1967, 256, 21, 6, 1⟩,
   ⟨1967, 1971, 256, 21, 6, 1⟩, ⟨1971, 1975, 256, 21, 6, 1⟩, ⟨1975, 1979, 256, 21, 6, 1⟩,
   ⟨1979, 1983, 256, 21, 6, 1⟩, ⟨1983, 1987, 256, 21, 6, 1⟩, ⟨1987, 1991, 256, 21, 6, 1⟩,
   ⟨1991, 1995, 256, 21, 6, 1⟩, ⟨1995, 1999, 256, 21, 6, 1⟩, ⟨1999, 2003, 256, 21, 6, 1⟩,
   ⟨2003, 2007, 256, 21, 6, 1⟩, ⟨2007, 2011, 256, 21, 6, 1⟩, ⟨2011, 2015, 256, 21, 6, 1⟩,
   ⟨2015, 2019, 256, 21, 6, 1⟩, ⟨2019, 2023, 256, 21, 6, 1⟩, ⟨2023, 2027, 256, 21, 6, 1⟩,
   ⟨2027, 2031, 256, 21, 6, 1⟩, ⟨2031, 2035, 256, 21, 6, 1⟩, ⟨2035, 2039, 256, 21, 6, 1⟩,
   ⟨2039, 2043, 256, 21, 6, 1⟩, ⟨2043, 2047, 256, 21, 6, 1⟩, ⟨2047, 2051, 256, 21, 6, 1⟩,
   ⟨2051, 2055, 256, 20, 6, 1⟩, ⟨2055, 2059, 256, 20, 6, 1⟩, ⟨2059, 2063, 256, 20, 6, 1⟩,
   ⟨2063, 2067, 256, 20, 6, 1⟩, ⟨2067, 2071, 256, 20, 6, 1⟩, ⟨2071, 2075, 256, 20, 6, 1⟩,
   ⟨2075, 2079, 256, 20, 6, 1⟩, ⟨2079, 2083, 256, 20, 6, 1⟩, ⟨2083, 2087, 256, 20, 6, 1⟩]
def pcp013_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨2087, 2091, 256, 20, 6, 1⟩, ⟨2091, 2095, 256, 20, 6, 1⟩, ⟨2095, 2099, 256, 20, 6, 1⟩,
   ⟨2099, 2103, 256, 20, 6, 1⟩, ⟨2103, 2107, 256, 20, 6, 1⟩, ⟨2107, 2111, 256, 20, 6, 1⟩,
   ⟨2111, 2115, 256, 20, 6, 1⟩, ⟨2115, 2119, 256, 20, 6, 1⟩, ⟨2119, 2123, 256, 20, 6, 1⟩,
   ⟨2123, 2127, 256, 20, 6, 1⟩, ⟨2127, 2131, 256, 20, 6, 1⟩, ⟨2131, 2135, 256, 20, 6, 1⟩,
   ⟨2135, 2139, 256, 20, 6, 1⟩, ⟨2139, 2143, 256, 20, 6, 1⟩, ⟨2143, 2147, 256, 20, 6, 1⟩,
   ⟨2147, 2151, 256, 20, 6, 1⟩, ⟨2151, 2155, 256, 20, 6, 1⟩, ⟨2155, 2159, 256, 20, 5, 1⟩,
   ⟨2159, 2163, 256, 20, 5, 1⟩, ⟨2163, 2167, 256, 20, 5, 1⟩, ⟨2167, 2171, 256, 20, 5, 1⟩,
   ⟨2171, 2175, 256, 20, 5, 1⟩, ⟨2175, 2179, 256, 20, 5, 1⟩, ⟨2179, 2183, 256, 20, 5, 1⟩,
   ⟨2183, 2187, 256, 20, 5, 1⟩, ⟨2187, 2191, 256, 20, 5, 1⟩, ⟨2191, 2195, 256, 20, 5, 1⟩,
   ⟨2195, 2199, 256, 20, 6, 1⟩, ⟨2199, 2203, 256, 20, 6, 1⟩, ⟨2203, 2207, 256, 20, 6, 1⟩,
   ⟨2207, 2211, 256, 20, 6, 1⟩, ⟨2211, 2215, 256, 20, 6, 1⟩, ⟨2215, 2219, 256, 20, 6, 1⟩,
   ⟨2219, 2223, 256, 20, 6, 1⟩, ⟨2223, 2227, 256, 20, 6, 1⟩, ⟨2227, 2231, 256, 20, 6, 1⟩,
   ⟨2231, 2235, 256, 20, 6, 1⟩, ⟨2235, 2239, 256, 20, 6, 1⟩, ⟨2239, 2243, 256, 20, 6, 1⟩,
   ⟨2243, 2247, 256, 20, 6, 1⟩, ⟨2247, 2251, 256, 20, 6, 1⟩, ⟨2251, 2255, 256, 20, 6, 1⟩,
   ⟨2255, 2259, 256, 20, 6, 1⟩, ⟨2259, 2263, 256, 20, 6, 1⟩, ⟨2263, 2267, 256, 20, 6, 1⟩,
   ⟨2267, 2271, 256, 20, 6, 1⟩, ⟨2271, 2275, 256, 20, 6, 1⟩, ⟨2275, 2279, 256, 20, 6, 1⟩,
   ⟨2279, 2283, 256, 20, 6, 1⟩, ⟨2283, 2287, 256, 20, 6, 1⟩, ⟨2287, 2291, 256, 20, 6, 1⟩,
   ⟨2291, 2295, 256, 20, 6, 1⟩, ⟨2295, 2299, 256, 20, 6, 1⟩, ⟨2299, 2303, 256, 20, 6, 1⟩,
   ⟨2303, 2307, 256, 20, 6, 1⟩, ⟨2307, 2311, 256, 20, 6, 1⟩, ⟨2311, 2315, 256, 20, 6, 1⟩,
   ⟨2315, 2319, 256, 20, 6, 1⟩, ⟨2319, 2323, 256, 20, 6, 1⟩, ⟨2323, 2327, 256, 20, 6, 1⟩]
def pcp013_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨2327, 2331, 256, 20, 6, 1⟩, ⟨2331, 2335, 256, 20, 6, 1⟩, ⟨2335, 2339, 256, 20, 6, 1⟩,
   ⟨2339, 2343, 256, 20, 6, 1⟩, ⟨2343, 2347, 256, 20, 6, 1⟩, ⟨2347, 2351, 256, 20, 6, 1⟩,
   ⟨2351, 2355, 256, 20, 6, 1⟩, ⟨2355, 2359, 256, 20, 6, 1⟩, ⟨2359, 2363, 256, 20, 6, 1⟩,
   ⟨2363, 2367, 256, 20, 6, 1⟩, ⟨2367, 2371, 256, 20, 6, 1⟩, ⟨2371, 2375, 256, 20, 6, 1⟩,
   ⟨2375, 2379, 256, 20, 6, 1⟩, ⟨2379, 2383, 256, 20, 6, 1⟩, ⟨2383, 2387, 256, 20, 6, 1⟩,
   ⟨2387, 2391, 256, 20, 6, 1⟩, ⟨2391, 2395, 256, 20, 6, 1⟩, ⟨2395, 2399, 256, 20, 6, 1⟩,
   ⟨2399, 2403, 256, 20, 6, 1⟩, ⟨2403, 2407, 256, 20, 6, 1⟩, ⟨2407, 2411, 256, 20, 6, 1⟩,
   ⟨2411, 2415, 256, 20, 6, 1⟩, ⟨2415, 2419, 256, 20, 6, 1⟩, ⟨2419, 2423, 256, 20, 6, 1⟩,
   ⟨2423, 2427, 256, 20, 7, 1⟩, ⟨2427, 2431, 256, 20, 7, 1⟩, ⟨2431, 2435, 256, 20, 7, 1⟩,
   ⟨2435, 2439, 256, 20, 8, 1⟩, ⟨2439, 2443, 256, 20, 7, 2⟩, ⟨2443, 2447, 256, 20, 7, 2⟩,
   ⟨2447, 2451, 256, 20, 7, 2⟩, ⟨2451, 2455, 256, 20, 9, 2⟩, ⟨2455, 2457, 256, 20, 6, 1⟩,
   ⟨2457, 2459, 256, 20, 6, 1⟩, ⟨2459, 2461, 256, 20, 6, 1⟩, ⟨2461, 2463, 256, 20, 6, 1⟩,
   ⟨2463, 2465, 256, 20, 6, 1⟩, ⟨2465, 2467, 256, 20, 6, 1⟩, ⟨2467, 2469, 256, 20, 6, 1⟩,
   ⟨2469, 2471, 256, 20, 6, 1⟩, ⟨2471, 2473, 256, 20, 6, 1⟩, ⟨2473, 2475, 256, 20, 6, 1⟩,
   ⟨2475, 2477, 256, 20, 6, 1⟩, ⟨2477, 2479, 256, 20, 6, 1⟩, ⟨2479, 2481, 256, 20, 6, 1⟩,
   ⟨2481, 2483, 256, 20, 6, 1⟩, ⟨2483, 2485, 256, 20, 6, 1⟩, ⟨2485, 2487, 256, 20, 6, 1⟩,
   ⟨2487, 2489, 256, 20, 7, 1⟩, ⟨2489, 2491, 256, 20, 7, 1⟩, ⟨2491, 2493, 256, 20, 7, 1⟩,
   ⟨2493, 2495, 256, 20, 7, 1⟩, ⟨2495, 2497, 256, 20, 7, 1⟩, ⟨2497, 2499, 256, 20, 7, 1⟩,
   ⟨2499, 2501, 256, 20, 7, 1⟩, ⟨2501, 2503, 256, 20, 7, 1⟩, ⟨2503, 2505, 256, 20, 7, 1⟩,
   ⟨2505, 2507, 256, 20, 7, 1⟩, ⟨2507, 2509, 256, 20, 7, 1⟩, ⟨2509, 2511, 256, 20, 7, 1⟩]
def pcp013_ev4_s1_boxes_c5 : List EvenFastBox :=
  [⟨2511, 2513, 256, 20, 7, 1⟩, ⟨2513, 2515, 256, 20, 7, 1⟩, ⟨2515, 2517, 256, 20, 7, 1⟩,
   ⟨2517, 2519, 256, 20, 7, 1⟩, ⟨2519, 2521, 256, 20, 7, 1⟩, ⟨2521, 2523, 256, 20, 7, 1⟩,
   ⟨2523, 2525, 256, 20, 7, 1⟩, ⟨2525, 2527, 256, 20, 7, 1⟩, ⟨2527, 2529, 256, 20, 7, 1⟩,
   ⟨2529, 2531, 256, 20, 7, 1⟩, ⟨2531, 2533, 256, 20, 7, 1⟩, ⟨2533, 2535, 256, 20, 7, 1⟩,
   ⟨2535, 2537, 256, 20, 7, 1⟩, ⟨2537, 2539, 256, 20, 6, 1⟩, ⟨2539, 2541, 256, 20, 6, 1⟩,
   ⟨2541, 2543, 256, 20, 6, 1⟩, ⟨2543, 2545, 256, 20, 6, 1⟩, ⟨2545, 2547, 256, 20, 6, 1⟩,
   ⟨2547, 2549, 256, 20, 6, 1⟩, ⟨2549, 2551, 256, 20, 6, 1⟩, ⟨2551, 2553, 256, 20, 6, 1⟩,
   ⟨2553, 2555, 256, 20, 6, 1⟩, ⟨2555, 2557, 256, 20, 6, 1⟩, ⟨2557, 2559, 256, 20, 6, 1⟩,
   ⟨2559, 2561, 256, 20, 6, 1⟩, ⟨2561, 2563, 256, 19, 6, 1⟩, ⟨2563, 2565, 256, 19, 6, 1⟩,
   ⟨2565, 2567, 256, 19, 6, 1⟩, ⟨2567, 2571, 256, 19, 7, 2⟩, ⟨2571, 2575, 256, 19, 7, 2⟩,
   ⟨2575, 2579, 256, 19, 6, 2⟩, ⟨2579, 2583, 256, 19, 7, 1⟩, ⟨2583, 2587, 256, 19, 6, 1⟩,
   ⟨2587, 2591, 256, 19, 6, 1⟩, ⟨2591, 2595, 256, 19, 6, 1⟩, ⟨2595, 2599, 256, 19, 6, 1⟩,
   ⟨2599, 2603, 256, 19, 6, 1⟩, ⟨2603, 2607, 256, 19, 6, 1⟩, ⟨2607, 2611, 256, 19, 6, 1⟩,
   ⟨2611, 2615, 256, 19, 6, 1⟩, ⟨2615, 2619, 256, 19, 6, 1⟩, ⟨2619, 2623, 256, 19, 6, 1⟩,
   ⟨2623, 2627, 256, 19, 6, 1⟩, ⟨2627, 2631, 256, 19, 6, 1⟩, ⟨2631, 2635, 256, 19, 6, 1⟩,
   ⟨2635, 2639, 256, 19, 6, 1⟩, ⟨2639, 2643, 256, 19, 5, 1⟩, ⟨2643, 2647, 256, 19, 5, 1⟩,
   ⟨2647, 2651, 256, 19, 5, 1⟩, ⟨2651, 2655, 256, 19, 5, 1⟩, ⟨2655, 2659, 256, 19, 5, 1⟩,
   ⟨2659, 2663, 256, 19, 5, 1⟩, ⟨2663, 2667, 256, 19, 5, 1⟩, ⟨2667, 2671, 256, 19, 5, 1⟩,
   ⟨2671, 2679, 256, 19, 7, 2⟩, ⟨2679, 2687, 256, 19, 6, 1⟩, ⟨2687, 2695, 256, 19, 6, 1⟩,
   ⟨2695, 2703, 256, 19, 6, 1⟩, ⟨2703, 2711, 256, 19, 6, 1⟩, ⟨2711, 2719, 256, 19, 5, 1⟩]
def pcp013_ev4_s1_boxes_c6 : List EvenFastBox :=
  [⟨2719, 2727, 256, 19, 5, 1⟩, ⟨2727, 2735, 256, 19, 5, 1⟩, ⟨2735, 2743, 256, 19, 5, 1⟩,
   ⟨2743, 2751, 256, 19, 5, 1⟩, ⟨2751, 2759, 256, 19, 5, 1⟩, ⟨2759, 2767, 256, 19, 5, 1⟩,
   ⟨2767, 2775, 256, 19, 5, 1⟩, ⟨2775, 2783, 256, 19, 5, 1⟩, ⟨2783, 2791, 256, 19, 5, 1⟩,
   ⟨2791, 2799, 256, 19, 5, 1⟩, ⟨2799, 2807, 256, 19, 5, 1⟩, ⟨2807, 2815, 256, 19, 5, 1⟩,
   ⟨2815, 2823, 256, 19, 5, 1⟩, ⟨2823, 2831, 256, 19, 5, 1⟩, ⟨2831, 2839, 256, 19, 5, 1⟩,
   ⟨2839, 2847, 256, 19, 5, 1⟩, ⟨2847, 2855, 256, 19, 5, 1⟩, ⟨2855, 2863, 256, 19, 5, 1⟩,
   ⟨2863, 2871, 256, 19, 5, 1⟩, ⟨2871, 2887, 256, 19, 7, 1⟩, ⟨2887, 2903, 256, 19, 5, 1⟩,
   ⟨2903, 2919, 256, 19, 5, 1⟩, ⟨2919, 2935, 256, 19, 5, 1⟩, ⟨2935, 2951, 256, 19, 5, 1⟩,
   ⟨2951, 2967, 256, 19, 5, 1⟩, ⟨2967, 2983, 256, 19, 5, 1⟩, ⟨2983, 2999, 256, 19, 5, 1⟩,
   ⟨2999, 3015, 256, 19, 4, 1⟩, ⟨3015, 3031, 256, 19, 4, 1⟩, ⟨3031, 3047, 256, 19, 4, 1⟩,
   ⟨3047, 3063, 256, 19, 4, 1⟩, ⟨3063, 3079, 256, 19, 4, 1⟩, ⟨3079, 3095, 256, 18, 4, 1⟩,
   ⟨3095, 3111, 256, 18, 4, 1⟩, ⟨3111, 3127, 256, 18, 4, 1⟩, ⟨3127, 3143, 256, 18, 4, 1⟩,
   ⟨3143, 3159, 256, 18, 4, 1⟩, ⟨3159, 3175, 256, 18, 4, 1⟩, ⟨3175, 3191, 256, 18, 4, 1⟩,
   ⟨3191, 3207, 256, 18, 4, 1⟩, ⟨3207, 3223, 256, 18, 4, 1⟩, ⟨3223, 3239, 256, 18, 4, 1⟩,
   ⟨3239, 3255, 256, 18, 4, 1⟩, ⟨3255, 3271, 256, 18, 4, 1⟩, ⟨3271, 3303, 256, 18, 5, 1⟩,
   ⟨3303, 3335, 256, 18, 5, 1⟩, ⟨3335, 3367, 256, 18, 4, 1⟩, ⟨3367, 3399, 256, 18, 4, 1⟩,
   ⟨3399, 3431, 256, 18, 4, 1⟩, ⟨3431, 3463, 256, 18, 4, 1⟩, ⟨3463, 3495, 256, 18, 4, 1⟩,
   ⟨3495, 3527, 256, 18, 4, 1⟩, ⟨3527, 3559, 256, 18, 4, 1⟩, ⟨3559, 3591, 256, 18, 4, 1⟩,
   ⟨3591, 3623, 256, 17, 4, 1⟩, ⟨3623, 3655, 256, 17, 4, 1⟩, ⟨3655, 3687, 256, 17, 4, 1⟩,
   ⟨3687, 3719, 256, 17, 4, 1⟩, ⟨3719, 3751, 256, 17, 4, 1⟩, ⟨3751, 3783, 256, 17, 4, 1⟩]
def pcp013_ev4_s1_boxes_c7 : List EvenFastBox :=
  [⟨3783, 3815, 256, 17, 3, 1⟩, ⟨3815, 3847, 256, 17, 3, 1⟩, ⟨3847, 3879, 256, 17, 3, 1⟩,
   ⟨3879, 3911, 256, 17, 3, 1⟩, ⟨3911, 3943, 256, 17, 3, 1⟩, ⟨3943, 3975, 256, 17, 3, 1⟩,
   ⟨3975, 4007, 256, 17, 3, 1⟩, ⟨4007, 4071, 256, 17, 4, 1⟩, ⟨4071, 4135, 256, 17, 4, 1⟩,
   ⟨4135, 4199, 256, 16, 4, 1⟩, ⟨4199, 4263, 256, 16, 4, 1⟩, ⟨4263, 4327, 256, 16, 4, 1⟩,
   ⟨4327, 4391, 256, 16, 4, 1⟩, ⟨4391, 4455, 256, 16, 3, 1⟩, ⟨4455, 4519, 256, 16, 3, 1⟩,
   ⟨4519, 4583, 256, 16, 3, 1⟩, ⟨4583, 4647, 256, 16, 3, 1⟩, ⟨4647, 4711, 256, 15, 3, 1⟩,
   ⟨4711, 4775, 256, 15, 3, 1⟩, ⟨4775, 4839, 256, 15, 3, 1⟩, ⟨4839, 4903, 256, 15, 3, 1⟩,
   ⟨4903, 4967, 256, 15, 3, 1⟩, ⟨4967, 5031, 256, 15, 3, 1⟩, ⟨5031, 5095, 256, 15, 3, 1⟩,
   ⟨5095, 5159, 256, 15, 3, 1⟩, ⟨5159, 5223, 256, 14, 3, 1⟩, ⟨5223, 5287, 256, 14, 3, 1⟩,
   ⟨5287, 5351, 256, 14, 3, 1⟩, ⟨5351, 5479, 256, 14, 4, 1⟩, ⟨5479, 5607, 256, 14, 4, 1⟩,
   ⟨5607, 5735, 256, 14, 4, 1⟩, ⟨5735, 5863, 256, 13, 3, 1⟩, ⟨5863, 5991, 256, 13, 3, 1⟩,
   ⟨5991, 6119, 256, 13, 3, 1⟩, ⟨6119, 6247, 256, 13, 3, 1⟩, ⟨6247, 6375, 256, 12, 3, 1⟩,
   ⟨6375, 6503, 256, 12, 3, 1⟩, ⟨6503, 6631, 256, 12, 3, 1⟩, ⟨6631, 6759, 256, 12, 3, 1⟩,
   ⟨6759, 6887, 256, 11, 3, 1⟩, ⟨6887, 7015, 256, 11, 3, 1⟩, ⟨7015, 7143, 256, 11, 3, 1⟩,
   ⟨7143, 7271, 256, 11, 3, 1⟩, ⟨7271, 7399, 256, 10, 3, 1⟩, ⟨7399, 7527, 256, 10, 3, 1⟩,
   ⟨7527, 7655, 256, 10, 3, 1⟩, ⟨7655, 7783, 256, 10, 3, 1⟩, ⟨7783, 7911, 256, 9, 3, 1⟩,
   ⟨7911, 8039, 256, 9, 3, 1⟩, ⟨8039, 8295, 256, 9, 4, 1⟩, ⟨8295, 8551, 256, 8, 3, 1⟩,
   ⟨8551, 8807, 256, 8, 3, 1⟩, ⟨8807, 9063, 256, 7, 3, 1⟩, ⟨9063, 9319, 256, 7, 3, 1⟩,
   ⟨9319, 9575, 256, 6, 3, 1⟩, ⟨9575, 9831, 256, 6, 3, 1⟩, ⟨9831, 10087, 256, 5, 3, 1⟩,
   ⟨10087, 10343, 256, 5, 3, 1⟩, ⟨10343, 10599, 256, 4, 3, 1⟩, ⟨10599, 10855, 256, 4, 3, 1⟩]
def pcp013_ev4_s1_boxes_c8 : List EvenFastBox :=
  [⟨10855, 11111, 256, 3, 3, 1⟩, ⟨11111, 11367, 256, 3, 3, 1⟩, ⟨11367, 11623, 256, 2, 2, 1⟩,
   ⟨11623, 11879, 256, 2, 2, 1⟩, ⟨11879, 12288, 256, 1, 1, 1⟩]
def pcp013_ev4_s1_boxes : List EvenFastBox :=
  pcp013_ev4_s1_boxes_c0 ++ pcp013_ev4_s1_boxes_c1 ++ pcp013_ev4_s1_boxes_c2 ++
  pcp013_ev4_s1_boxes_c3 ++ pcp013_ev4_s1_boxes_c4 ++ pcp013_ev4_s1_boxes_c5 ++
  pcp013_ev4_s1_boxes_c6 ++ pcp013_ev4_s1_boxes_c7 ++ pcp013_ev4_s1_boxes_c8
private theorem pcp013_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      1715 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      2759 512 (pcp013_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_59 <|
  hr
private theorem pcp013_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      1859 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      1715 256 (pcp013_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_119 <|
  hr
private theorem pcp013_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      2087 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      1859 256 (pcp013_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_179 <|
  hr
private theorem pcp013_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      2327 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      2087 256 (pcp013_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_239 <|
  hr
private theorem pcp013_ev4_s1_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      2511 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      2327 256 (pcp013_ev4_s1_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_299 <|
  hr
private theorem pcp013_ev4_s1_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      2719 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      2511 256 (pcp013_ev4_s1_boxes_c5 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_309 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_310 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_311 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_312 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_313 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_314 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_315 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_316 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_317 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_318 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_319 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_320 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_321 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_322 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_323 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_324 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_325 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_326 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_327 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_328 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_329 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_330 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_331 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_332 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_333 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_334 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_335 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_336 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_337 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_338 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_339 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_340 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_341 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_342 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_343 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_344 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_345 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_346 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_347 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_348 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_349 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_350 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_351 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_352 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_353 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_354 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_355 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_356 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_357 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_358 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_359 <|
  hr
private theorem pcp013_ev4_s1_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      3783 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      2719 256 (pcp013_ev4_s1_boxes_c6 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_360 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_361 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_362 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_363 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_364 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_365 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_366 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_367 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_368 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_369 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_370 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_371 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_372 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_373 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_374 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_375 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_376 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_377 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_378 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_379 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_380 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_381 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_382 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_383 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_384 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_385 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_386 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_387 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_388 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_389 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_390 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_391 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_392 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_393 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_394 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_395 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_396 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_397 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_398 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_399 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_400 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_401 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_402 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_403 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_404 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_405 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_406 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_407 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_408 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_409 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_410 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_411 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_412 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_413 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_414 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_415 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_416 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_417 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_418 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_419 <|
  hr
private theorem pcp013_ev4_s1_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      10855 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      3783 256 (pcp013_ev4_s1_boxes_c7 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_420 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_421 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_422 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_423 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_424 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_425 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_426 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_427 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_428 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_429 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_430 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_431 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_432 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_433 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_434 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_435 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_436 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_437 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_438 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_439 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_440 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_441 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_442 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_443 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_444 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_445 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_446 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_447 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_448 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_449 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_450 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_451 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_452 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_453 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_454 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_455 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_456 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_457 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_458 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_459 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_460 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_461 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_462 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_463 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_464 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_465 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_466 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_467 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_468 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_469 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_470 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_471 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_472 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_473 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_474 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_475 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_476 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_477 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_478 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_479 <|
  hr
private theorem pcp013_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      10855 256 pcp013_ev4_s1_boxes_c8 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_480 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_481 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_482 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_483 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp013_ev4_s1_484 <|
  checkEvenSegFast_nil (by decide)
theorem pcp013_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp013_m11 pcp013_m12 pcp013_m22
      pcp013_m11Col pcp013_m12Col pcp013_m22Col
      pcp013_hsI pcp013_hσI pcp013_heI
      4 48 1 12288 256
      2759 512 pcp013_ev4_s1_boxes = true :=
  pcp013_ev4_s1_ok_s0 <|
  pcp013_ev4_s1_ok_s1 <|
  pcp013_ev4_s1_ok_s2 <|
  pcp013_ev4_s1_ok_s3 <|
  pcp013_ev4_s1_ok_s4 <|
  pcp013_ev4_s1_ok_s5 <|
  pcp013_ev4_s1_ok_s6 <|
  pcp013_ev4_s1_ok_s7 <|
  pcp013_ev4_s1_ok_last

theorem pcp013_ev4_s1 :
    OnRect 2060 2068 5440 5465 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 4
        2759 512 12288 256) :=
  pcp013_evenSeg 4 2759 512 (by decide) 12288 256 (by decide)
    pcp013_ev4_s1_boxes rfl pcp013_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
