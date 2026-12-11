/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbaaCore

/-!
# Mixed Odd Chunk 5 for `[0.51675,0.516875]x[1.39,1.39025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t04_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbaa_od5_0 :
    m9t04_04bbaa_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_1 :
    m9t04_04bbaa_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_2 :
    m9t04_04bbaa_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_3 :
    m9t04_04bbaa_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_4 :
    m9t04_04bbaa_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_5 :
    m9t04_04bbaa_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_6 :
    m9t04_04bbaa_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_7 :
    m9t04_04bbaa_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_8 :
    m9t04_04bbaa_odBoxOk 5
      ⟨203, 204, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_9 :
    m9t04_04bbaa_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_10 :
    m9t04_04bbaa_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_11 :
    m9t04_04bbaa_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_12 :
    m9t04_04bbaa_odBoxOk 5
      ⟨411, 412, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_13 :
    m9t04_04bbaa_odBoxOk 5
      ⟨412, 413, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_14 :
    m9t04_04bbaa_odBoxOk 5
      ⟨826, 827, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_15 :
    m9t04_04bbaa_odBoxOk 5
      ⟨827, 828, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_16 :
    m9t04_04bbaa_odBoxOk 5
      ⟨828, 829, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_17 :
    m9t04_04bbaa_odBoxOk 5
      ⟨829, 830, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_18 :
    m9t04_04bbaa_odBoxOk 5
      ⟨830, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_19 :
    m9t04_04bbaa_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_20 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1664, 1665, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_21 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1665, 1666, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_22 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1666, 1667, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_23 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1667, 1669, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_24 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1669, 1671, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_25 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1671, 1673, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_26 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1673, 1675, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_27 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1675, 1677, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_28 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1677, 1679, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_29 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1679, 1681, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_30 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1681, 1683, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_31 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1683, 1685, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_32 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1685, 1687, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_33 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1687, 1689, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_34 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1689, 1691, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_35 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1691, 1693, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_36 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1693, 1695, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_37 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1695, 1697, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_38 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1697, 1701, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_39 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1701, 1705, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_40 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1705, 1709, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_41 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1709, 1713, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_42 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1713, 1717, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_43 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1717, 1721, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_44 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1721, 1725, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_45 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1725, 1729, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_46 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1729, 1733, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_47 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1733, 1737, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_48 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1737, 1741, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_49 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1741, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_50 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1745, 1749, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_51 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1749, 1751, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_52 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1751, 1753, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_53 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1753, 1755, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_54 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1755, 1757, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_55 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1757, 1759, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_56 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1759, 1761, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_57 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1761, 1763, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_58 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1763, 1765, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_59 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1765, 1767, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_60 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1767, 1769, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_61 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1769, 1771, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_62 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1771, 1773, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_63 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1773, 1775, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_64 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1775, 1777, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_65 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1777, 1779, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_66 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1779, 1781, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_67 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1781, 1783, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_68 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1783, 1785, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_69 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1785, 1787, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_70 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1787, 1789, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_71 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1789, 1791, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_72 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1791, 1793, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_73 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1793, 1795, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_74 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1795, 1797, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_75 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1797, 1801, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_76 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1801, 1805, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_77 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1805, 1809, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_78 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1809, 1813, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_79 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1813, 1817, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_80 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1817, 1821, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_81 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1821, 1825, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_82 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1825, 1829, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_83 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1829, 1837, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_84 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1837, 1845, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_85 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1845, 1853, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_86 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1853, 1861, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_87 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1861, 1869, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_88 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1869, 1877, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_89 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1877, 1885, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_90 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1885, 1893, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_91 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1893, 1909, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_92 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1909, 1925, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_93 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1925, 1941, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_94 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1941, 1957, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_95 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1957, 1973, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_96 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1973, 1989, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_97 :
    m9t04_04bbaa_odBoxOk 5
      ⟨1989, 2005, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_98 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2005, 2021, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_99 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2021, 2053, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_100 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2053, 2085, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_101 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2085, 2117, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_102 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2117, 2149, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_103 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2149, 2181, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_104 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2181, 2213, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_105 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2213, 2245, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_106 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2245, 2277, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_107 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2277, 2309, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_108 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2309, 2373, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_109 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2373, 2437, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_110 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2437, 2501, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_111 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2501, 2565, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_112 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2565, 2629, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_113 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2629, 2693, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_114 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2693, 2757, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_115 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2757, 2821, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_116 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2821, 2885, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_117 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2885, 2949, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_118 :
    m9t04_04bbaa_odBoxOk 5
      ⟨2949, 3013, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_119 :
    m9t04_04bbaa_odBoxOk 5
      ⟨3013, 3077, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_120 :
    m9t04_04bbaa_odBoxOk 5
      ⟨3077, 3205, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_121 :
    m9t04_04bbaa_odBoxOk 5
      ⟨3205, 3333, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_122 :
    m9t04_04bbaa_odBoxOk 5
      ⟨3333, 3461, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_123 :
    m9t04_04bbaa_odBoxOk 5
      ⟨3461, 3589, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_124 :
    m9t04_04bbaa_odBoxOk 5
      ⟨3589, 3717, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_125 :
    m9t04_04bbaa_odBoxOk 5
      ⟨3717, 3845, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_126 :
    m9t04_04bbaa_odBoxOk 5
      ⟨3845, 3973, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_127 :
    m9t04_04bbaa_odBoxOk 5
      ⟨3973, 4101, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_128 :
    m9t04_04bbaa_odBoxOk 5
      ⟨4101, 4229, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_129 :
    m9t04_04bbaa_odBoxOk 5
      ⟨4229, 4357, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_130 :
    m9t04_04bbaa_odBoxOk 5
      ⟨4357, 4485, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_131 :
    m9t04_04bbaa_odBoxOk 5
      ⟨4485, 4613, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_132 :
    m9t04_04bbaa_odBoxOk 5
      ⟨4613, 4741, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_133 :
    m9t04_04bbaa_odBoxOk 5
      ⟨4741, 4869, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_134 :
    m9t04_04bbaa_odBoxOk 5
      ⟨4869, 4997, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_135 :
    m9t04_04bbaa_odBoxOk 5
      ⟨4997, 5125, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_136 :
    m9t04_04bbaa_odBoxOk 5
      ⟨5125, 5381, 256, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_137 :
    m9t04_04bbaa_odBoxOk 5
      ⟨5381, 5637, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_138 :
    m9t04_04bbaa_odBoxOk 5
      ⟨5637, 5893, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_139 :
    m9t04_04bbaa_odBoxOk 5
      ⟨5893, 6149, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_140 :
    m9t04_04bbaa_odBoxOk 5
      ⟨6149, 6405, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_141 :
    m9t04_04bbaa_odBoxOk 5
      ⟨6405, 6661, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_142 :
    m9t04_04bbaa_odBoxOk 5
      ⟨6661, 6917, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_143 :
    m9t04_04bbaa_odBoxOk 5
      ⟨6917, 7173, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_144 :
    m9t04_04bbaa_odBoxOk 5
      ⟨7173, 7429, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_145 :
    m9t04_04bbaa_odBoxOk 5
      ⟨7429, 7685, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_146 :
    m9t04_04bbaa_odBoxOk 5
      ⟨7685, 7941, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_147 :
    m9t04_04bbaa_odBoxOk 5
      ⟨7941, 8197, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_148 :
    m9t04_04bbaa_odBoxOk 5
      ⟨8197, 8453, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_149 :
    m9t04_04bbaa_odBoxOk 5
      ⟨8453, 8709, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_150 :
    m9t04_04bbaa_odBoxOk 5
      ⟨8709, 9221, 256, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_151 :
    m9t04_04bbaa_odBoxOk 5
      ⟨9221, 9733, 256, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_152 :
    m9t04_04bbaa_odBoxOk 5
      ⟨9733, 10245, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_153 :
    m9t04_04bbaa_odBoxOk 5
      ⟨10245, 10757, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_154 :
    m9t04_04bbaa_odBoxOk 5
      ⟨10757, 11269, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_155 :
    m9t04_04bbaa_odBoxOk 5
      ⟨22538, 23557, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_156 :
    m9t04_04bbaa_odBoxOk 5
      ⟨23557, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 5
      48 1
      1767 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 5
      48 1
      6 1 (m9t04_04bbaa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_59 <|
  hr
private theorem m9t04_04bbaa_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 5
      48 1
      3077 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 5
      48 1
      1767 256 (m9t04_04bbaa_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_119 <|
  hr
private theorem m9t04_04bbaa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 5
      48 1
      3077 256 m9t04_04bbaa_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od5_156 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_04bbaa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 5
      48 1
      6 1 m9t04_04bbaa_od5_boxes = true :=
  m9t04_04bbaa_od5_ok_s0 <|
  m9t04_04bbaa_od5_ok_s1 <|
  m9t04_04bbaa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
