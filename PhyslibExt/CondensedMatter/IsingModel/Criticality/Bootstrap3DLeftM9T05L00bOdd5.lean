/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T05L00bCore

/-!
# Mixed Odd Chunk 5 for `[0.51675,0.517]x[1.39225,1.3925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t05l_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05l_00b_od5_0 :
    m9t05l_00b_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_1 :
    m9t05l_00b_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_2 :
    m9t05l_00b_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_3 :
    m9t05l_00b_odBoxOk 5
      ⟨99, 100, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_4 :
    m9t05l_00b_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_5 :
    m9t05l_00b_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_6 :
    m9t05l_00b_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_7 :
    m9t05l_00b_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_8 :
    m9t05l_00b_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_9 :
    m9t05l_00b_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_10 :
    m9t05l_00b_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_11 :
    m9t05l_00b_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_12 :
    m9t05l_00b_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_13 :
    m9t05l_00b_odBoxOk 5
      ⟨413, 414, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_14 :
    m9t05l_00b_odBoxOk 5
      ⟨414, 415, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_15 :
    m9t05l_00b_odBoxOk 5
      ⟨830, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_16 :
    m9t05l_00b_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_17 :
    m9t05l_00b_odBoxOk 5
      ⟨832, 833, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_18 :
    m9t05l_00b_odBoxOk 5
      ⟨1666, 1667, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_19 :
    m9t05l_00b_odBoxOk 5
      ⟨1667, 1668, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_20 :
    m9t05l_00b_odBoxOk 5
      ⟨1668, 1669, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_21 :
    m9t05l_00b_odBoxOk 5
      ⟨1669, 1670, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_22 :
    m9t05l_00b_odBoxOk 5
      ⟨1670, 1671, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_23 :
    m9t05l_00b_odBoxOk 5
      ⟨1671, 1672, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_24 :
    m9t05l_00b_odBoxOk 5
      ⟨1672, 1673, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_25 :
    m9t05l_00b_odBoxOk 5
      ⟨1673, 1674, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_26 :
    m9t05l_00b_odBoxOk 5
      ⟨1674, 1675, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_27 :
    m9t05l_00b_odBoxOk 5
      ⟨1675, 1676, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_28 :
    m9t05l_00b_odBoxOk 5
      ⟨1676, 1677, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_29 :
    m9t05l_00b_odBoxOk 5
      ⟨1677, 1679, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_30 :
    m9t05l_00b_odBoxOk 5
      ⟨1679, 1681, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_31 :
    m9t05l_00b_odBoxOk 5
      ⟨1681, 1683, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_32 :
    m9t05l_00b_odBoxOk 5
      ⟨1683, 1685, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_33 :
    m9t05l_00b_odBoxOk 5
      ⟨1685, 1687, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_34 :
    m9t05l_00b_odBoxOk 5
      ⟨1687, 1689, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_35 :
    m9t05l_00b_odBoxOk 5
      ⟨1689, 1691, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_36 :
    m9t05l_00b_odBoxOk 5
      ⟨1691, 1693, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_37 :
    m9t05l_00b_odBoxOk 5
      ⟨1693, 1695, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_38 :
    m9t05l_00b_odBoxOk 5
      ⟨1695, 1697, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_39 :
    m9t05l_00b_odBoxOk 5
      ⟨1697, 1699, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_40 :
    m9t05l_00b_odBoxOk 5
      ⟨1699, 1701, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_41 :
    m9t05l_00b_odBoxOk 5
      ⟨1701, 1703, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_42 :
    m9t05l_00b_odBoxOk 5
      ⟨1703, 1705, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_43 :
    m9t05l_00b_odBoxOk 5
      ⟨1705, 1707, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_44 :
    m9t05l_00b_odBoxOk 5
      ⟨1707, 1709, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_45 :
    m9t05l_00b_odBoxOk 5
      ⟨1709, 1711, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_46 :
    m9t05l_00b_odBoxOk 5
      ⟨1711, 1715, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_47 :
    m9t05l_00b_odBoxOk 5
      ⟨1715, 1719, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_48 :
    m9t05l_00b_odBoxOk 5
      ⟨1719, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_49 :
    m9t05l_00b_odBoxOk 5
      ⟨1723, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_50 :
    m9t05l_00b_odBoxOk 5
      ⟨1727, 1731, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_51 :
    m9t05l_00b_odBoxOk 5
      ⟨1731, 1735, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_52 :
    m9t05l_00b_odBoxOk 5
      ⟨1735, 1739, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_53 :
    m9t05l_00b_odBoxOk 5
      ⟨1739, 1743, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_54 :
    m9t05l_00b_odBoxOk 5
      ⟨1743, 1745, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_55 :
    m9t05l_00b_odBoxOk 5
      ⟨1745, 1747, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_56 :
    m9t05l_00b_odBoxOk 5
      ⟨1747, 1749, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_57 :
    m9t05l_00b_odBoxOk 5
      ⟨1749, 1751, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_58 :
    m9t05l_00b_odBoxOk 5
      ⟨1751, 1753, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_59 :
    m9t05l_00b_odBoxOk 5
      ⟨1753, 1755, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_60 :
    m9t05l_00b_odBoxOk 5
      ⟨1755, 1757, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_61 :
    m9t05l_00b_odBoxOk 5
      ⟨1757, 1759, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_62 :
    m9t05l_00b_odBoxOk 5
      ⟨1759, 1761, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_63 :
    m9t05l_00b_odBoxOk 5
      ⟨1761, 1763, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_64 :
    m9t05l_00b_odBoxOk 5
      ⟨1763, 1765, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_65 :
    m9t05l_00b_odBoxOk 5
      ⟨1765, 1767, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_66 :
    m9t05l_00b_odBoxOk 5
      ⟨1767, 1769, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_67 :
    m9t05l_00b_odBoxOk 5
      ⟨1769, 1771, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_68 :
    m9t05l_00b_odBoxOk 5
      ⟨1771, 1773, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_69 :
    m9t05l_00b_odBoxOk 5
      ⟨1773, 1775, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_70 :
    m9t05l_00b_odBoxOk 5
      ⟨1775, 1777, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_71 :
    m9t05l_00b_odBoxOk 5
      ⟨1777, 1779, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_72 :
    m9t05l_00b_odBoxOk 5
      ⟨1779, 1781, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_73 :
    m9t05l_00b_odBoxOk 5
      ⟨1781, 1783, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_74 :
    m9t05l_00b_odBoxOk 5
      ⟨1783, 1785, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_75 :
    m9t05l_00b_odBoxOk 5
      ⟨1785, 1787, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_76 :
    m9t05l_00b_odBoxOk 5
      ⟨1787, 1789, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_77 :
    m9t05l_00b_odBoxOk 5
      ⟨1789, 1791, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_78 :
    m9t05l_00b_odBoxOk 5
      ⟨1791, 1793, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_79 :
    m9t05l_00b_odBoxOk 5
      ⟨1793, 1795, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_80 :
    m9t05l_00b_odBoxOk 5
      ⟨1795, 1797, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_81 :
    m9t05l_00b_odBoxOk 5
      ⟨1797, 1799, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_82 :
    m9t05l_00b_odBoxOk 5
      ⟨1799, 1803, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_83 :
    m9t05l_00b_odBoxOk 5
      ⟨1803, 1807, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_84 :
    m9t05l_00b_odBoxOk 5
      ⟨1807, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_85 :
    m9t05l_00b_odBoxOk 5
      ⟨1811, 1815, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_86 :
    m9t05l_00b_odBoxOk 5
      ⟨1815, 1819, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_87 :
    m9t05l_00b_odBoxOk 5
      ⟨1819, 1823, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_88 :
    m9t05l_00b_odBoxOk 5
      ⟨1823, 1827, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_89 :
    m9t05l_00b_odBoxOk 5
      ⟨1827, 1831, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_90 :
    m9t05l_00b_odBoxOk 5
      ⟨1831, 1839, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_91 :
    m9t05l_00b_odBoxOk 5
      ⟨1839, 1847, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_92 :
    m9t05l_00b_odBoxOk 5
      ⟨1847, 1855, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_93 :
    m9t05l_00b_odBoxOk 5
      ⟨1855, 1863, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_94 :
    m9t05l_00b_odBoxOk 5
      ⟨1863, 1871, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_95 :
    m9t05l_00b_odBoxOk 5
      ⟨1871, 1879, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_96 :
    m9t05l_00b_odBoxOk 5
      ⟨1879, 1887, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_97 :
    m9t05l_00b_odBoxOk 5
      ⟨1887, 1895, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_98 :
    m9t05l_00b_odBoxOk 5
      ⟨1895, 1911, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_99 :
    m9t05l_00b_odBoxOk 5
      ⟨1911, 1927, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_100 :
    m9t05l_00b_odBoxOk 5
      ⟨1927, 1943, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_101 :
    m9t05l_00b_odBoxOk 5
      ⟨1943, 1959, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_102 :
    m9t05l_00b_odBoxOk 5
      ⟨1959, 1975, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_103 :
    m9t05l_00b_odBoxOk 5
      ⟨1975, 1991, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_104 :
    m9t05l_00b_odBoxOk 5
      ⟨1991, 2007, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_105 :
    m9t05l_00b_odBoxOk 5
      ⟨2007, 2023, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_106 :
    m9t05l_00b_odBoxOk 5
      ⟨2023, 2055, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_107 :
    m9t05l_00b_odBoxOk 5
      ⟨2055, 2087, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_108 :
    m9t05l_00b_odBoxOk 5
      ⟨2087, 2119, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_109 :
    m9t05l_00b_odBoxOk 5
      ⟨2119, 2151, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_110 :
    m9t05l_00b_odBoxOk 5
      ⟨2151, 2183, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_111 :
    m9t05l_00b_odBoxOk 5
      ⟨2183, 2215, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_112 :
    m9t05l_00b_odBoxOk 5
      ⟨2215, 2247, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_113 :
    m9t05l_00b_odBoxOk 5
      ⟨2247, 2279, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_114 :
    m9t05l_00b_odBoxOk 5
      ⟨2279, 2343, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_115 :
    m9t05l_00b_odBoxOk 5
      ⟨2343, 2407, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_116 :
    m9t05l_00b_odBoxOk 5
      ⟨2407, 2471, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_117 :
    m9t05l_00b_odBoxOk 5
      ⟨2471, 2535, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_118 :
    m9t05l_00b_odBoxOk 5
      ⟨2535, 2599, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_119 :
    m9t05l_00b_odBoxOk 5
      ⟨2599, 2663, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_120 :
    m9t05l_00b_odBoxOk 5
      ⟨2663, 2727, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_121 :
    m9t05l_00b_odBoxOk 5
      ⟨2727, 2791, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_122 :
    m9t05l_00b_odBoxOk 5
      ⟨2791, 2855, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_123 :
    m9t05l_00b_odBoxOk 5
      ⟨2855, 2919, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_124 :
    m9t05l_00b_odBoxOk 5
      ⟨2919, 3047, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_125 :
    m9t05l_00b_odBoxOk 5
      ⟨3047, 3175, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_126 :
    m9t05l_00b_odBoxOk 5
      ⟨3175, 3303, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_127 :
    m9t05l_00b_odBoxOk 5
      ⟨3303, 3431, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_128 :
    m9t05l_00b_odBoxOk 5
      ⟨3431, 3559, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_129 :
    m9t05l_00b_odBoxOk 5
      ⟨3559, 3687, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_130 :
    m9t05l_00b_odBoxOk 5
      ⟨3687, 3815, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_131 :
    m9t05l_00b_odBoxOk 5
      ⟨3815, 3943, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_132 :
    m9t05l_00b_odBoxOk 5
      ⟨3943, 4071, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_133 :
    m9t05l_00b_odBoxOk 5
      ⟨4071, 4199, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_134 :
    m9t05l_00b_odBoxOk 5
      ⟨4199, 4327, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_135 :
    m9t05l_00b_odBoxOk 5
      ⟨4327, 4455, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_136 :
    m9t05l_00b_odBoxOk 5
      ⟨4455, 4711, 256, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_137 :
    m9t05l_00b_odBoxOk 5
      ⟨4711, 4967, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_138 :
    m9t05l_00b_odBoxOk 5
      ⟨4967, 5223, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_139 :
    m9t05l_00b_odBoxOk 5
      ⟨5223, 5479, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_140 :
    m9t05l_00b_odBoxOk 5
      ⟨5479, 5735, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_141 :
    m9t05l_00b_odBoxOk 5
      ⟨5735, 5991, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_142 :
    m9t05l_00b_odBoxOk 5
      ⟨5991, 6247, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_143 :
    m9t05l_00b_odBoxOk 5
      ⟨6247, 6503, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_144 :
    m9t05l_00b_odBoxOk 5
      ⟨6503, 6759, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_145 :
    m9t05l_00b_odBoxOk 5
      ⟨6759, 7015, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_146 :
    m9t05l_00b_odBoxOk 5
      ⟨7015, 7271, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_147 :
    m9t05l_00b_odBoxOk 5
      ⟨7271, 7783, 256, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_148 :
    m9t05l_00b_odBoxOk 5
      ⟨7783, 8295, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_149 :
    m9t05l_00b_odBoxOk 5
      ⟨8295, 8807, 256, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_150 :
    m9t05l_00b_odBoxOk 5
      ⟨8807, 9319, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_151 :
    m9t05l_00b_odBoxOk 5
      ⟨9319, 9831, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_152 :
    m9t05l_00b_odBoxOk 5
      ⟨9831, 10343, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_153 :
    m9t05l_00b_odBoxOk 5
      ⟨10343, 10855, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_154 :
    m9t05l_00b_odBoxOk 5
      ⟨10855, 11367, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_155 :
    m9t05l_00b_odBoxOk 5
      ⟨11367, 12288, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 5
      48 1
      1755 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 5
      48 1
      6 1 (m9t05l_00b_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_59 <|
  hr
private theorem m9t05l_00b_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 5
      48 1
      2663 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 5
      48 1
      1755 256 (m9t05l_00b_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_119 <|
  hr
private theorem m9t05l_00b_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 5
      48 1
      2663 256 m9t05l_00b_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od5_155 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05l_00b_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 5
      48 1
      6 1 m9t05l_00b_od5_boxes = true :=
  m9t05l_00b_od5_ok_s0 <|
  m9t05l_00b_od5_ok_s1 <|
  m9t05l_00b_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
