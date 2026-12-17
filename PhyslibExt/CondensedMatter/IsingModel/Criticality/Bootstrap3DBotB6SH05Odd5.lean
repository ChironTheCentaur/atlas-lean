/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH05Core

/-!
# Mixed Odd Chunk 5 for `[0.51735,0.5177]x[1.39725,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6sh_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_05_od5_0 :
    b6sh_05_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_1 :
    b6sh_05_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_2 :
    b6sh_05_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_3 :
    b6sh_05_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_4 :
    b6sh_05_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_5 :
    b6sh_05_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_6 :
    b6sh_05_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_7 :
    b6sh_05_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_8 :
    b6sh_05_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_9 :
    b6sh_05_odBoxOk 5
      ⟨204, 205, 32, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_10 :
    b6sh_05_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_11 :
    b6sh_05_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_12 :
    b6sh_05_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_13 :
    b6sh_05_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_14 :
    b6sh_05_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_15 :
    b6sh_05_odBoxOk 5
      ⟨415, 416, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_16 :
    b6sh_05_odBoxOk 5
      ⟨832, 833, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_17 :
    b6sh_05_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_18 :
    b6sh_05_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_19 :
    b6sh_05_odBoxOk 5
      ⟨835, 836, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_20 :
    b6sh_05_odBoxOk 5
      ⟨836, 837, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_21 :
    b6sh_05_odBoxOk 5
      ⟨837, 838, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_22 :
    b6sh_05_odBoxOk 5
      ⟨1676, 1677, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_23 :
    b6sh_05_odBoxOk 5
      ⟨1677, 1678, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_24 :
    b6sh_05_odBoxOk 5
      ⟨1678, 1679, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_25 :
    b6sh_05_odBoxOk 5
      ⟨1679, 1680, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_26 :
    b6sh_05_odBoxOk 5
      ⟨1680, 1681, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_27 :
    b6sh_05_odBoxOk 5
      ⟨1681, 1682, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_28 :
    b6sh_05_odBoxOk 5
      ⟨1682, 1683, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_29 :
    b6sh_05_odBoxOk 5
      ⟨1683, 1684, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_30 :
    b6sh_05_odBoxOk 5
      ⟨1684, 1685, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_31 :
    b6sh_05_odBoxOk 5
      ⟨1685, 1686, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_32 :
    b6sh_05_odBoxOk 5
      ⟨1686, 1687, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_33 :
    b6sh_05_odBoxOk 5
      ⟨1687, 1688, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_34 :
    b6sh_05_odBoxOk 5
      ⟨1688, 1689, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_35 :
    b6sh_05_odBoxOk 5
      ⟨1689, 1690, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_36 :
    b6sh_05_odBoxOk 5
      ⟨1690, 1691, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_37 :
    b6sh_05_odBoxOk 5
      ⟨1691, 1692, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_38 :
    b6sh_05_odBoxOk 5
      ⟨1692, 1693, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_39 :
    b6sh_05_odBoxOk 5
      ⟨1693, 1694, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_40 :
    b6sh_05_odBoxOk 5
      ⟨1694, 1695, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_41 :
    b6sh_05_odBoxOk 5
      ⟨1695, 1696, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_42 :
    b6sh_05_odBoxOk 5
      ⟨1696, 1697, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_43 :
    b6sh_05_odBoxOk 5
      ⟨1697, 1698, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_44 :
    b6sh_05_odBoxOk 5
      ⟨1698, 1699, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_45 :
    b6sh_05_odBoxOk 5
      ⟨1699, 1701, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_46 :
    b6sh_05_odBoxOk 5
      ⟨1701, 1703, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_47 :
    b6sh_05_odBoxOk 5
      ⟨1703, 1705, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_48 :
    b6sh_05_odBoxOk 5
      ⟨1705, 1707, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_49 :
    b6sh_05_odBoxOk 5
      ⟨1707, 1709, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_50 :
    b6sh_05_odBoxOk 5
      ⟨1709, 1711, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_51 :
    b6sh_05_odBoxOk 5
      ⟨1711, 1713, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_52 :
    b6sh_05_odBoxOk 5
      ⟨1713, 1715, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_53 :
    b6sh_05_odBoxOk 5
      ⟨1715, 1717, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_54 :
    b6sh_05_odBoxOk 5
      ⟨1717, 1719, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_55 :
    b6sh_05_odBoxOk 5
      ⟨1719, 1721, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_56 :
    b6sh_05_odBoxOk 5
      ⟨1721, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_57 :
    b6sh_05_odBoxOk 5
      ⟨1723, 1725, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_58 :
    b6sh_05_odBoxOk 5
      ⟨1725, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_59 :
    b6sh_05_odBoxOk 5
      ⟨1727, 1729, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_60 :
    b6sh_05_odBoxOk 5
      ⟨1729, 1731, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_61 :
    b6sh_05_odBoxOk 5
      ⟨1731, 1733, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_62 :
    b6sh_05_odBoxOk 5
      ⟨1733, 1735, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_63 :
    b6sh_05_odBoxOk 5
      ⟨1735, 1737, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_64 :
    b6sh_05_odBoxOk 5
      ⟨1737, 1739, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_65 :
    b6sh_05_odBoxOk 5
      ⟨1739, 1741, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_66 :
    b6sh_05_odBoxOk 5
      ⟨1741, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_67 :
    b6sh_05_odBoxOk 5
      ⟨1743, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_68 :
    b6sh_05_odBoxOk 5
      ⟨1745, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_69 :
    b6sh_05_odBoxOk 5
      ⟨1747, 1749, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_70 :
    b6sh_05_odBoxOk 5
      ⟨1749, 1751, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_71 :
    b6sh_05_odBoxOk 5
      ⟨1751, 1753, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_72 :
    b6sh_05_odBoxOk 5
      ⟨1753, 1755, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_73 :
    b6sh_05_odBoxOk 5
      ⟨1755, 1757, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_74 :
    b6sh_05_odBoxOk 5
      ⟨1757, 1759, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_75 :
    b6sh_05_odBoxOk 5
      ⟨1759, 1761, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_76 :
    b6sh_05_odBoxOk 5
      ⟨1761, 1763, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_77 :
    b6sh_05_odBoxOk 5
      ⟨1763, 1765, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_78 :
    b6sh_05_odBoxOk 5
      ⟨1765, 1767, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_79 :
    b6sh_05_odBoxOk 5
      ⟨1767, 1769, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_80 :
    b6sh_05_odBoxOk 5
      ⟨1769, 1771, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_81 :
    b6sh_05_odBoxOk 5
      ⟨1771, 1773, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_82 :
    b6sh_05_odBoxOk 5
      ⟨1773, 1775, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_83 :
    b6sh_05_odBoxOk 5
      ⟨1775, 1776, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_84 :
    b6sh_05_odBoxOk 5
      ⟨1776, 1777, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_85 :
    b6sh_05_odBoxOk 5
      ⟨1777, 1778, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_86 :
    b6sh_05_odBoxOk 5
      ⟨1778, 1779, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_87 :
    b6sh_05_odBoxOk 5
      ⟨1779, 1780, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_88 :
    b6sh_05_odBoxOk 5
      ⟨1780, 1781, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_89 :
    b6sh_05_odBoxOk 5
      ⟨1781, 1782, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_90 :
    b6sh_05_odBoxOk 5
      ⟨1782, 1783, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_91 :
    b6sh_05_odBoxOk 5
      ⟨1783, 1784, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_92 :
    b6sh_05_odBoxOk 5
      ⟨1784, 1785, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_93 :
    b6sh_05_odBoxOk 5
      ⟨1785, 1786, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_94 :
    b6sh_05_odBoxOk 5
      ⟨1786, 1787, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_95 :
    b6sh_05_odBoxOk 5
      ⟨1787, 1789, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_96 :
    b6sh_05_odBoxOk 5
      ⟨1789, 1791, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_97 :
    b6sh_05_odBoxOk 5
      ⟨1791, 1793, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_98 :
    b6sh_05_odBoxOk 5
      ⟨1793, 1795, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_99 :
    b6sh_05_odBoxOk 5
      ⟨1795, 1797, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_100 :
    b6sh_05_odBoxOk 5
      ⟨1797, 1799, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_101 :
    b6sh_05_odBoxOk 5
      ⟨1799, 1801, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_102 :
    b6sh_05_odBoxOk 5
      ⟨1801, 1803, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_103 :
    b6sh_05_odBoxOk 5
      ⟨1803, 1805, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_104 :
    b6sh_05_odBoxOk 5
      ⟨1805, 1807, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_105 :
    b6sh_05_odBoxOk 5
      ⟨1807, 1809, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_106 :
    b6sh_05_odBoxOk 5
      ⟨1809, 1811, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_107 :
    b6sh_05_odBoxOk 5
      ⟨1811, 1813, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_108 :
    b6sh_05_odBoxOk 5
      ⟨1813, 1817, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_109 :
    b6sh_05_odBoxOk 5
      ⟨1817, 1821, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_110 :
    b6sh_05_odBoxOk 5
      ⟨1821, 1825, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_111 :
    b6sh_05_odBoxOk 5
      ⟨1825, 1829, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_112 :
    b6sh_05_odBoxOk 5
      ⟨1829, 1833, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_113 :
    b6sh_05_odBoxOk 5
      ⟨1833, 1837, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_114 :
    b6sh_05_odBoxOk 5
      ⟨1837, 1841, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_115 :
    b6sh_05_odBoxOk 5
      ⟨1841, 1845, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_116 :
    b6sh_05_odBoxOk 5
      ⟨1845, 1849, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_117 :
    b6sh_05_odBoxOk 5
      ⟨1849, 1853, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_118 :
    b6sh_05_odBoxOk 5
      ⟨1853, 1861, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_119 :
    b6sh_05_odBoxOk 5
      ⟨1861, 1869, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_120 :
    b6sh_05_odBoxOk 5
      ⟨1869, 1877, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_121 :
    b6sh_05_odBoxOk 5
      ⟨1877, 1885, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_122 :
    b6sh_05_odBoxOk 5
      ⟨1885, 1893, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_123 :
    b6sh_05_odBoxOk 5
      ⟨1893, 1901, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_124 :
    b6sh_05_odBoxOk 5
      ⟨1901, 1909, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_125 :
    b6sh_05_odBoxOk 5
      ⟨1909, 1917, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_126 :
    b6sh_05_odBoxOk 5
      ⟨1917, 1925, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_127 :
    b6sh_05_odBoxOk 5
      ⟨1925, 1933, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_128 :
    b6sh_05_odBoxOk 5
      ⟨1933, 1949, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_129 :
    b6sh_05_odBoxOk 5
      ⟨1949, 1965, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_130 :
    b6sh_05_odBoxOk 5
      ⟨1965, 1981, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_131 :
    b6sh_05_odBoxOk 5
      ⟨1981, 1997, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_132 :
    b6sh_05_odBoxOk 5
      ⟨1997, 2013, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_133 :
    b6sh_05_odBoxOk 5
      ⟨2013, 2029, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_134 :
    b6sh_05_odBoxOk 5
      ⟨2029, 2045, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_135 :
    b6sh_05_odBoxOk 5
      ⟨2045, 2061, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_136 :
    b6sh_05_odBoxOk 5
      ⟨2061, 2077, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_137 :
    b6sh_05_odBoxOk 5
      ⟨2077, 2093, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_138 :
    b6sh_05_odBoxOk 5
      ⟨2093, 2109, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_139 :
    b6sh_05_odBoxOk 5
      ⟨2109, 2141, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_140 :
    b6sh_05_odBoxOk 5
      ⟨2141, 2173, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_141 :
    b6sh_05_odBoxOk 5
      ⟨2173, 2205, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_142 :
    b6sh_05_odBoxOk 5
      ⟨2205, 2237, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_143 :
    b6sh_05_odBoxOk 5
      ⟨2237, 2269, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_144 :
    b6sh_05_odBoxOk 5
      ⟨2269, 2301, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_145 :
    b6sh_05_odBoxOk 5
      ⟨2301, 2333, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_146 :
    b6sh_05_odBoxOk 5
      ⟨2333, 2365, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_147 :
    b6sh_05_odBoxOk 5
      ⟨2365, 2397, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_148 :
    b6sh_05_odBoxOk 5
      ⟨2397, 2429, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_149 :
    b6sh_05_odBoxOk 5
      ⟨2429, 2461, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_150 :
    b6sh_05_odBoxOk 5
      ⟨2461, 2493, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_151 :
    b6sh_05_odBoxOk 5
      ⟨2493, 2557, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_152 :
    b6sh_05_odBoxOk 5
      ⟨2557, 2621, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_153 :
    b6sh_05_odBoxOk 5
      ⟨2621, 2685, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_154 :
    b6sh_05_odBoxOk 5
      ⟨2685, 2749, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_155 :
    b6sh_05_odBoxOk 5
      ⟨2749, 2813, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_156 :
    b6sh_05_odBoxOk 5
      ⟨2813, 2877, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_157 :
    b6sh_05_odBoxOk 5
      ⟨2877, 2941, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_158 :
    b6sh_05_odBoxOk 5
      ⟨2941, 3005, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_159 :
    b6sh_05_odBoxOk 5
      ⟨3005, 3069, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_160 :
    b6sh_05_odBoxOk 5
      ⟨3069, 3133, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_161 :
    b6sh_05_odBoxOk 5
      ⟨3133, 3197, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_162 :
    b6sh_05_odBoxOk 5
      ⟨3197, 3261, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_163 :
    b6sh_05_odBoxOk 5
      ⟨3261, 3325, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_164 :
    b6sh_05_odBoxOk 5
      ⟨3325, 3389, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_165 :
    b6sh_05_odBoxOk 5
      ⟨3389, 3453, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_166 :
    b6sh_05_odBoxOk 5
      ⟨3453, 3581, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_167 :
    b6sh_05_odBoxOk 5
      ⟨3581, 3709, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_168 :
    b6sh_05_odBoxOk 5
      ⟨3709, 3837, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_169 :
    b6sh_05_odBoxOk 5
      ⟨3837, 3965, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_170 :
    b6sh_05_odBoxOk 5
      ⟨3965, 4093, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_171 :
    b6sh_05_odBoxOk 5
      ⟨4093, 4221, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_172 :
    b6sh_05_odBoxOk 5
      ⟨4221, 4349, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_173 :
    b6sh_05_odBoxOk 5
      ⟨4349, 4477, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_174 :
    b6sh_05_odBoxOk 5
      ⟨4477, 4605, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_175 :
    b6sh_05_odBoxOk 5
      ⟨4605, 4733, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_176 :
    b6sh_05_odBoxOk 5
      ⟨4733, 4861, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_177 :
    b6sh_05_odBoxOk 5
      ⟨4861, 4989, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_178 :
    b6sh_05_odBoxOk 5
      ⟨4989, 5117, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_179 :
    b6sh_05_odBoxOk 5
      ⟨5117, 5245, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_180 :
    b6sh_05_odBoxOk 5
      ⟨5245, 5373, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_181 :
    b6sh_05_odBoxOk 5
      ⟨5373, 5629, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_182 :
    b6sh_05_odBoxOk 5
      ⟨5629, 5885, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_183 :
    b6sh_05_odBoxOk 5
      ⟨5885, 6141, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_184 :
    b6sh_05_odBoxOk 5
      ⟨6141, 6397, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_185 :
    b6sh_05_odBoxOk 5
      ⟨6397, 6653, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_186 :
    b6sh_05_odBoxOk 5
      ⟨6653, 6909, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_187 :
    b6sh_05_odBoxOk 5
      ⟨6909, 7165, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_188 :
    b6sh_05_odBoxOk 5
      ⟨7165, 7421, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_189 :
    b6sh_05_odBoxOk 5
      ⟨7421, 7677, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_190 :
    b6sh_05_odBoxOk 5
      ⟨7677, 7933, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_191 :
    b6sh_05_odBoxOk 5
      ⟨7933, 8189, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_192 :
    b6sh_05_odBoxOk 5
      ⟨8189, 8445, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_193 :
    b6sh_05_odBoxOk 5
      ⟨8445, 8701, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_194 :
    b6sh_05_odBoxOk 5
      ⟨8701, 8957, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_195 :
    b6sh_05_odBoxOk 5
      ⟨8957, 9469, 256, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_196 :
    b6sh_05_odBoxOk 5
      ⟨9469, 9981, 256, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_197 :
    b6sh_05_odBoxOk 5
      ⟨9981, 10493, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_198 :
    b6sh_05_odBoxOk 5
      ⟨10493, 11005, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_199 :
    b6sh_05_odBoxOk 5
      ⟨11005, 11517, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_200 :
    b6sh_05_odBoxOk 5
      ⟨23034, 23805, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_201 :
    b6sh_05_odBoxOk 5
      ⟨23805, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 5
      48 1
      1729 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 5
      48 1
      6 1 (b6sh_05_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_59 <|
  hr
private theorem b6sh_05_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 5
      48 1
      1869 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 5
      48 1
      1729 256 (b6sh_05_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_119 <|
  hr
private theorem b6sh_05_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 5
      48 1
      5245 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 5
      48 1
      1869 256 (b6sh_05_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_179 <|
  hr
private theorem b6sh_05_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 5
      48 1
      5245 256 b6sh_05_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od5_201 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_05_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 5
      48 1
      6 1 b6sh_05_od5_boxes = true :=
  b6sh_05_od5_ok_s0 <|
  b6sh_05_od5_ok_s1 <|
  b6sh_05_od5_ok_s2 <|
  b6sh_05_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
