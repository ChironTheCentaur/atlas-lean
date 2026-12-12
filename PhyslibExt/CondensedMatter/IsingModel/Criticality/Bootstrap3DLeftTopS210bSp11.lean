/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 11 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..24]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp24_0 :
    ltS210b_boxOk 24 ⟨1600, 1601, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_1 :
    ltS210b_boxOk 24 ⟨1601, 1603, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_2 :
    ltS210b_boxOk 24 ⟨1603, 1605, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_3 :
    ltS210b_boxOk 24 ⟨1605, 1607, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_4 :
    ltS210b_boxOk 24 ⟨1607, 1609, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_5 :
    ltS210b_boxOk 24 ⟨1609, 1611, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_6 :
    ltS210b_boxOk 24 ⟨1611, 1613, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_7 :
    ltS210b_boxOk 24 ⟨1613, 1615, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_8 :
    ltS210b_boxOk 24 ⟨1615, 1617, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_9 :
    ltS210b_boxOk 24 ⟨1617, 1619, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_10 :
    ltS210b_boxOk 24 ⟨1619, 1623, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_11 :
    ltS210b_boxOk 24 ⟨1623, 1627, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_12 :
    ltS210b_boxOk 24 ⟨1627, 1631, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_13 :
    ltS210b_boxOk 24 ⟨1631, 1635, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_14 :
    ltS210b_boxOk 24 ⟨1635, 1639, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_15 :
    ltS210b_boxOk 24 ⟨1639, 1643, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_16 :
    ltS210b_boxOk 24 ⟨1643, 1647, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_17 :
    ltS210b_boxOk 24 ⟨1647, 1651, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_18 :
    ltS210b_boxOk 24 ⟨1651, 1655, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_19 :
    ltS210b_boxOk 24 ⟨1655, 1659, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_20 :
    ltS210b_boxOk 24 ⟨1659, 1663, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_21 :
    ltS210b_boxOk 24 ⟨1663, 1667, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_22 :
    ltS210b_boxOk 24 ⟨1667, 1671, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_23 :
    ltS210b_boxOk 24 ⟨1671, 1675, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_24 :
    ltS210b_boxOk 24 ⟨1675, 1679, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_25 :
    ltS210b_boxOk 24 ⟨1679, 1683, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_26 :
    ltS210b_boxOk 24 ⟨1683, 1687, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_27 :
    ltS210b_boxOk 24 ⟨1687, 1691, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_28 :
    ltS210b_boxOk 24 ⟨1691, 1695, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_29 :
    ltS210b_boxOk 24 ⟨1695, 1699, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_30 :
    ltS210b_boxOk 24 ⟨1699, 1703, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_31 :
    ltS210b_boxOk 24 ⟨1703, 1707, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_32 :
    ltS210b_boxOk 24 ⟨1707, 1711, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_33 :
    ltS210b_boxOk 24 ⟨1711, 1715, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_34 :
    ltS210b_boxOk 24 ⟨1715, 1719, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_35 :
    ltS210b_boxOk 24 ⟨1719, 1723, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_36 :
    ltS210b_boxOk 24 ⟨1723, 1727, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_37 :
    ltS210b_boxOk 24 ⟨1727, 1731, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_38 :
    ltS210b_boxOk 24 ⟨1731, 1739, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_39 :
    ltS210b_boxOk 24 ⟨1739, 1747, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_40 :
    ltS210b_boxOk 24 ⟨1747, 1755, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_41 :
    ltS210b_boxOk 24 ⟨1755, 1763, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_42 :
    ltS210b_boxOk 24 ⟨1763, 1771, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_43 :
    ltS210b_boxOk 24 ⟨1771, 1779, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_44 :
    ltS210b_boxOk 24 ⟨1779, 1787, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_45 :
    ltS210b_boxOk 24 ⟨1787, 1795, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_46 :
    ltS210b_boxOk 24 ⟨1795, 1803, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_47 :
    ltS210b_boxOk 24 ⟨1803, 1811, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_48 :
    ltS210b_boxOk 24 ⟨1811, 1819, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_49 :
    ltS210b_boxOk 24 ⟨1819, 1827, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_50 :
    ltS210b_boxOk 24 ⟨1827, 1835, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_51 :
    ltS210b_boxOk 24 ⟨1835, 1843, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_52 :
    ltS210b_boxOk 24 ⟨1843, 1851, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_53 :
    ltS210b_boxOk 24 ⟨1851, 1859, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_54 :
    ltS210b_boxOk 24 ⟨1859, 1867, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_55 :
    ltS210b_boxOk 24 ⟨1867, 1875, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_56 :
    ltS210b_boxOk 24 ⟨1875, 1883, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_57 :
    ltS210b_boxOk 24 ⟨1883, 1891, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_58 :
    ltS210b_boxOk 24 ⟨1891, 1899, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_59 :
    ltS210b_boxOk 24 ⟨1899, 1907, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_60 :
    ltS210b_boxOk 24 ⟨1907, 1915, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_61 :
    ltS210b_boxOk 24 ⟨1915, 1923, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_62 :
    ltS210b_boxOk 24 ⟨1923, 1931, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_63 :
    ltS210b_boxOk 24 ⟨1931, 1939, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_64 :
    ltS210b_boxOk 24 ⟨1939, 1947, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_65 :
    ltS210b_boxOk 24 ⟨1947, 1955, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_66 :
    ltS210b_boxOk 24 ⟨1955, 1971, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_67 :
    ltS210b_boxOk 24 ⟨1971, 1987, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_68 :
    ltS210b_boxOk 24 ⟨1987, 2003, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_69 :
    ltS210b_boxOk 24 ⟨2003, 2019, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_70 :
    ltS210b_boxOk 24 ⟨2019, 2035, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_71 :
    ltS210b_boxOk 24 ⟨2035, 2051, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_72 :
    ltS210b_boxOk 24 ⟨2051, 2067, 64, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_73 :
    ltS210b_boxOk 24 ⟨2067, 2083, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_74 :
    ltS210b_boxOk 24 ⟨2083, 2099, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_75 :
    ltS210b_boxOk 24 ⟨2099, 2115, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_76 :
    ltS210b_boxOk 24 ⟨2115, 2131, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_77 :
    ltS210b_boxOk 24 ⟨2131, 2147, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_78 :
    ltS210b_boxOk 24 ⟨2147, 2163, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_79 :
    ltS210b_boxOk 24 ⟨2163, 2179, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_80 :
    ltS210b_boxOk 24 ⟨2179, 2195, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_81 :
    ltS210b_boxOk 24 ⟨2195, 2211, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_82 :
    ltS210b_boxOk 24 ⟨2211, 2227, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_83 :
    ltS210b_boxOk 24 ⟨2227, 2243, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_84 :
    ltS210b_boxOk 24 ⟨2243, 2259, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_85 :
    ltS210b_boxOk 24 ⟨2259, 2275, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_86 :
    ltS210b_boxOk 24 ⟨2275, 2291, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_87 :
    ltS210b_boxOk 24 ⟨2291, 2307, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_88 :
    ltS210b_boxOk 24 ⟨2307, 2339, 64, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_89 :
    ltS210b_boxOk 24 ⟨2339, 2371, 64, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_90 :
    ltS210b_boxOk 24 ⟨2371, 2403, 64, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_91 :
    ltS210b_boxOk 24 ⟨2403, 2435, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_92 :
    ltS210b_boxOk 24 ⟨2435, 2467, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_93 :
    ltS210b_boxOk 24 ⟨2467, 2499, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_94 :
    ltS210b_boxOk 24 ⟨2499, 2531, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_95 :
    ltS210b_boxOk 24 ⟨2531, 2563, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_96 :
    ltS210b_boxOk 24 ⟨2563, 2595, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_97 :
    ltS210b_boxOk 24 ⟨2595, 2627, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_98 :
    ltS210b_boxOk 24 ⟨2627, 2659, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_99 :
    ltS210b_boxOk 24 ⟨2659, 2691, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_100 :
    ltS210b_boxOk 24 ⟨2691, 2723, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_101 :
    ltS210b_boxOk 24 ⟨2723, 2755, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_102 :
    ltS210b_boxOk 24 ⟨2755, 2787, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_103 :
    ltS210b_boxOk 24 ⟨2787, 2819, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_104 :
    ltS210b_boxOk 24 ⟨2819, 2851, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_105 :
    ltS210b_boxOk 24 ⟨2851, 2883, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_106 :
    ltS210b_boxOk 24 ⟨2883, 2915, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_107 :
    ltS210b_boxOk 24 ⟨2915, 2947, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_108 :
    ltS210b_boxOk 24 ⟨2947, 3011, 64, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_109 :
    ltS210b_boxOk 24 ⟨3011, 3075, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_110 :
    ltS210b_boxOk 24 ⟨3075, 3139, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_111 :
    ltS210b_boxOk 24 ⟨3139, 3203, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_112 :
    ltS210b_boxOk 24 ⟨3203, 3267, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_113 :
    ltS210b_boxOk 24 ⟨3267, 3331, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_114 :
    ltS210b_boxOk 24 ⟨3331, 3395, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_115 :
    ltS210b_boxOk 24 ⟨3395, 3459, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_116 :
    ltS210b_boxOk 24 ⟨3459, 3523, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_117 :
    ltS210b_boxOk 24 ⟨3523, 3587, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_118 :
    ltS210b_boxOk 24 ⟨3587, 3651, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_119 :
    ltS210b_boxOk 24 ⟨3651, 3715, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_120 :
    ltS210b_boxOk 24 ⟨7430, 7555, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_121 :
    ltS210b_boxOk 24 ⟨7555, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp24_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      24 60 1
      1907 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      24 60 1
      25 1 (ltS210b_sp24_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_59 <|
  hr
private theorem ltS210b_sp24_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      24 60 1
      3715 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      24 60 1
      1907 64 (ltS210b_sp24_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_119 <|
  hr
private theorem ltS210b_sp24_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      24 60 1
      3715 64 ltS210b_sp24_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp24_121 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      24 60 1
      25 1 ltS210b_sp24_boxes = true :=
  ltS210b_sp24_ok_s0 <|
  ltS210b_sp24_ok_s1 <|
  ltS210b_sp24_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
