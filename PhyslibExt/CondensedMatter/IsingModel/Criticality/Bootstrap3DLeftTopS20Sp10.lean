/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 10 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..22]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp22_0 :
    ltS20_boxOk 22 ⟨1472, 1473, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_1 :
    ltS20_boxOk 22 ⟨1473, 1475, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_2 :
    ltS20_boxOk 22 ⟨1475, 1477, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_3 :
    ltS20_boxOk 22 ⟨1477, 1479, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_4 :
    ltS20_boxOk 22 ⟨1479, 1481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_5 :
    ltS20_boxOk 22 ⟨1481, 1483, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_6 :
    ltS20_boxOk 22 ⟨1483, 1485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_7 :
    ltS20_boxOk 22 ⟨1485, 1487, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_8 :
    ltS20_boxOk 22 ⟨1487, 1489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_9 :
    ltS20_boxOk 22 ⟨1489, 1491, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_10 :
    ltS20_boxOk 22 ⟨1491, 1493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_11 :
    ltS20_boxOk 22 ⟨1493, 1495, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_12 :
    ltS20_boxOk 22 ⟨1495, 1499, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_13 :
    ltS20_boxOk 22 ⟨1499, 1503, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_14 :
    ltS20_boxOk 22 ⟨1503, 1507, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_15 :
    ltS20_boxOk 22 ⟨1507, 1511, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_16 :
    ltS20_boxOk 22 ⟨1511, 1515, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_17 :
    ltS20_boxOk 22 ⟨1515, 1519, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_18 :
    ltS20_boxOk 22 ⟨1519, 1523, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_19 :
    ltS20_boxOk 22 ⟨1523, 1527, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_20 :
    ltS20_boxOk 22 ⟨1527, 1531, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_21 :
    ltS20_boxOk 22 ⟨1531, 1535, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_22 :
    ltS20_boxOk 22 ⟨1535, 1539, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_23 :
    ltS20_boxOk 22 ⟨1539, 1543, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_24 :
    ltS20_boxOk 22 ⟨1543, 1547, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_25 :
    ltS20_boxOk 22 ⟨1547, 1551, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_26 :
    ltS20_boxOk 22 ⟨1551, 1555, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_27 :
    ltS20_boxOk 22 ⟨1555, 1559, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_28 :
    ltS20_boxOk 22 ⟨1559, 1563, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_29 :
    ltS20_boxOk 22 ⟨1563, 1567, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_30 :
    ltS20_boxOk 22 ⟨1567, 1571, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_31 :
    ltS20_boxOk 22 ⟨1571, 1575, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_32 :
    ltS20_boxOk 22 ⟨1575, 1579, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_33 :
    ltS20_boxOk 22 ⟨1579, 1583, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_34 :
    ltS20_boxOk 22 ⟨1583, 1587, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_35 :
    ltS20_boxOk 22 ⟨1587, 1591, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_36 :
    ltS20_boxOk 22 ⟨1591, 1595, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_37 :
    ltS20_boxOk 22 ⟨1595, 1599, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_38 :
    ltS20_boxOk 22 ⟨1599, 1603, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_39 :
    ltS20_boxOk 22 ⟨1603, 1607, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_40 :
    ltS20_boxOk 22 ⟨1607, 1611, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_41 :
    ltS20_boxOk 22 ⟨1611, 1615, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_42 :
    ltS20_boxOk 22 ⟨1615, 1623, 64, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_43 :
    ltS20_boxOk 22 ⟨1623, 1631, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_44 :
    ltS20_boxOk 22 ⟨1631, 1639, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_45 :
    ltS20_boxOk 22 ⟨1639, 1647, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_46 :
    ltS20_boxOk 22 ⟨1647, 1655, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_47 :
    ltS20_boxOk 22 ⟨1655, 1663, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_48 :
    ltS20_boxOk 22 ⟨1663, 1671, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_49 :
    ltS20_boxOk 22 ⟨1671, 1679, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_50 :
    ltS20_boxOk 22 ⟨1679, 1687, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_51 :
    ltS20_boxOk 22 ⟨1687, 1695, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_52 :
    ltS20_boxOk 22 ⟨1695, 1703, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_53 :
    ltS20_boxOk 22 ⟨1703, 1711, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_54 :
    ltS20_boxOk 22 ⟨1711, 1719, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_55 :
    ltS20_boxOk 22 ⟨1719, 1727, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_56 :
    ltS20_boxOk 22 ⟨1727, 1735, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_57 :
    ltS20_boxOk 22 ⟨1735, 1743, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_58 :
    ltS20_boxOk 22 ⟨1743, 1751, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_59 :
    ltS20_boxOk 22 ⟨1751, 1759, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_60 :
    ltS20_boxOk 22 ⟨1759, 1767, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_61 :
    ltS20_boxOk 22 ⟨1767, 1775, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_62 :
    ltS20_boxOk 22 ⟨1775, 1783, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_63 :
    ltS20_boxOk 22 ⟨1783, 1791, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_64 :
    ltS20_boxOk 22 ⟨1791, 1799, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_65 :
    ltS20_boxOk 22 ⟨1799, 1807, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_66 :
    ltS20_boxOk 22 ⟨1807, 1815, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_67 :
    ltS20_boxOk 22 ⟨1815, 1823, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_68 :
    ltS20_boxOk 22 ⟨1823, 1831, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_69 :
    ltS20_boxOk 22 ⟨1831, 1839, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_70 :
    ltS20_boxOk 22 ⟨1839, 1855, 64, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_71 :
    ltS20_boxOk 22 ⟨1855, 1871, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_72 :
    ltS20_boxOk 22 ⟨1871, 1887, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_73 :
    ltS20_boxOk 22 ⟨1887, 1903, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_74 :
    ltS20_boxOk 22 ⟨1903, 1919, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_75 :
    ltS20_boxOk 22 ⟨1919, 1935, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_76 :
    ltS20_boxOk 22 ⟨1935, 1951, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_77 :
    ltS20_boxOk 22 ⟨1951, 1967, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_78 :
    ltS20_boxOk 22 ⟨1967, 1983, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_79 :
    ltS20_boxOk 22 ⟨1983, 1999, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_80 :
    ltS20_boxOk 22 ⟨1999, 2015, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_81 :
    ltS20_boxOk 22 ⟨2015, 2031, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_82 :
    ltS20_boxOk 22 ⟨2031, 2047, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_83 :
    ltS20_boxOk 22 ⟨2047, 2063, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_84 :
    ltS20_boxOk 22 ⟨2063, 2079, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_85 :
    ltS20_boxOk 22 ⟨2079, 2095, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_86 :
    ltS20_boxOk 22 ⟨2095, 2111, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_87 :
    ltS20_boxOk 22 ⟨2111, 2127, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_88 :
    ltS20_boxOk 22 ⟨2127, 2143, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_89 :
    ltS20_boxOk 22 ⟨2143, 2159, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_90 :
    ltS20_boxOk 22 ⟨2159, 2175, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_91 :
    ltS20_boxOk 22 ⟨2175, 2191, 64, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_92 :
    ltS20_boxOk 22 ⟨2191, 2207, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_93 :
    ltS20_boxOk 22 ⟨2207, 2239, 64, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_94 :
    ltS20_boxOk 22 ⟨2239, 2271, 64, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_95 :
    ltS20_boxOk 22 ⟨2271, 2303, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_96 :
    ltS20_boxOk 22 ⟨2303, 2335, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_97 :
    ltS20_boxOk 22 ⟨2335, 2367, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_98 :
    ltS20_boxOk 22 ⟨2367, 2399, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_99 :
    ltS20_boxOk 22 ⟨2399, 2431, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_100 :
    ltS20_boxOk 22 ⟨2431, 2463, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_101 :
    ltS20_boxOk 22 ⟨2463, 2495, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_102 :
    ltS20_boxOk 22 ⟨2495, 2527, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_103 :
    ltS20_boxOk 22 ⟨2527, 2559, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_104 :
    ltS20_boxOk 22 ⟨2559, 2591, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_105 :
    ltS20_boxOk 22 ⟨2591, 2623, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_106 :
    ltS20_boxOk 22 ⟨2623, 2655, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_107 :
    ltS20_boxOk 22 ⟨2655, 2687, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_108 :
    ltS20_boxOk 22 ⟨2687, 2719, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_109 :
    ltS20_boxOk 22 ⟨2719, 2751, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_110 :
    ltS20_boxOk 22 ⟨2751, 2783, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_111 :
    ltS20_boxOk 22 ⟨2783, 2815, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_112 :
    ltS20_boxOk 22 ⟨2815, 2847, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_113 :
    ltS20_boxOk 22 ⟨2847, 2911, 64, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_114 :
    ltS20_boxOk 22 ⟨2911, 2975, 64, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_115 :
    ltS20_boxOk 22 ⟨2975, 3039, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_116 :
    ltS20_boxOk 22 ⟨3039, 3103, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_117 :
    ltS20_boxOk 22 ⟨3103, 3167, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_118 :
    ltS20_boxOk 22 ⟨3167, 3231, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_119 :
    ltS20_boxOk 22 ⟨3231, 3295, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_120 :
    ltS20_boxOk 22 ⟨3295, 3359, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_121 :
    ltS20_boxOk 22 ⟨3359, 3423, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_122 :
    ltS20_boxOk 22 ⟨3423, 3487, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_123 :
    ltS20_boxOk 22 ⟨3487, 3584, 64, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp22_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      22 56 1
      1759 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      22 56 1
      23 1 (ltS20_sp22_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_59 <|
  hr
private theorem ltS20_sp22_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      22 56 1
      3295 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      22 56 1
      1759 64 (ltS20_sp22_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_119 <|
  hr
private theorem ltS20_sp22_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      22 56 1
      3295 64 ltS20_sp22_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp22_123 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      22 56 1
      23 1 ltS20_sp22_boxes = true :=
  ltS20_sp22_ok_s0 <|
  ltS20_sp22_ok_s1 <|
  ltS20_sp22_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
