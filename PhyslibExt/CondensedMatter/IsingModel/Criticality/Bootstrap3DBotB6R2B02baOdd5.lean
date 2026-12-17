/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02baCore

/-!
# Mixed Odd Chunk 5 for `[0.518225,0.5184]x[1.3975,1.39775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r2b_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_02ba_od5_0 :
    b6r2b_02ba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_1 :
    b6r2b_02ba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_2 :
    b6r2b_02ba_odBoxOk 5
      ⟨98, 99, 16, 42, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_3 :
    b6r2b_02ba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_4 :
    b6r2b_02ba_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_5 :
    b6r2b_02ba_odBoxOk 5
      ⟨200, 201, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_6 :
    b6r2b_02ba_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_7 :
    b6r2b_02ba_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_8 :
    b6r2b_02ba_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_9 :
    b6r2b_02ba_odBoxOk 5
      ⟨405, 406, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_10 :
    b6r2b_02ba_odBoxOk 5
      ⟨812, 813, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_11 :
    b6r2b_02ba_odBoxOk 5
      ⟨813, 814, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_12 :
    b6r2b_02ba_odBoxOk 5
      ⟨814, 815, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_13 :
    b6r2b_02ba_odBoxOk 5
      ⟨815, 816, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_14 :
    b6r2b_02ba_odBoxOk 5
      ⟨816, 817, 128, 42, 18, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_15 :
    b6r2b_02ba_odBoxOk 5
      ⟨1634, 1635, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_16 :
    b6r2b_02ba_odBoxOk 5
      ⟨1635, 1636, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_17 :
    b6r2b_02ba_odBoxOk 5
      ⟨1636, 1637, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_18 :
    b6r2b_02ba_odBoxOk 5
      ⟨1637, 1638, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_19 :
    b6r2b_02ba_odBoxOk 5
      ⟨1638, 1639, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_20 :
    b6r2b_02ba_odBoxOk 5
      ⟨1639, 1641, 256, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_21 :
    b6r2b_02ba_odBoxOk 5
      ⟨1641, 1643, 256, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_22 :
    b6r2b_02ba_odBoxOk 5
      ⟨1643, 1645, 256, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_23 :
    b6r2b_02ba_odBoxOk 5
      ⟨1645, 1647, 256, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_24 :
    b6r2b_02ba_odBoxOk 5
      ⟨1647, 1649, 256, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_25 :
    b6r2b_02ba_odBoxOk 5
      ⟨1649, 1653, 256, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_26 :
    b6r2b_02ba_odBoxOk 5
      ⟨1653, 1657, 256, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_27 :
    b6r2b_02ba_odBoxOk 5
      ⟨1657, 1661, 256, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_28 :
    b6r2b_02ba_odBoxOk 5
      ⟨1661, 1665, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_29 :
    b6r2b_02ba_odBoxOk 5
      ⟨1665, 1669, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_30 :
    b6r2b_02ba_odBoxOk 5
      ⟨1669, 1673, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_31 :
    b6r2b_02ba_odBoxOk 5
      ⟨1673, 1677, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_32 :
    b6r2b_02ba_odBoxOk 5
      ⟨1677, 1681, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_33 :
    b6r2b_02ba_odBoxOk 5
      ⟨1681, 1685, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_34 :
    b6r2b_02ba_odBoxOk 5
      ⟨1685, 1689, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_35 :
    b6r2b_02ba_odBoxOk 5
      ⟨1689, 1693, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_36 :
    b6r2b_02ba_odBoxOk 5
      ⟨1693, 1697, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_37 :
    b6r2b_02ba_odBoxOk 5
      ⟨1697, 1701, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_38 :
    b6r2b_02ba_odBoxOk 5
      ⟨1701, 1705, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_39 :
    b6r2b_02ba_odBoxOk 5
      ⟨1705, 1709, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_40 :
    b6r2b_02ba_odBoxOk 5
      ⟨1709, 1713, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_41 :
    b6r2b_02ba_odBoxOk 5
      ⟨1713, 1717, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_42 :
    b6r2b_02ba_odBoxOk 5
      ⟨1717, 1721, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_43 :
    b6r2b_02ba_odBoxOk 5
      ⟨1721, 1725, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_44 :
    b6r2b_02ba_odBoxOk 5
      ⟨1725, 1729, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_45 :
    b6r2b_02ba_odBoxOk 5
      ⟨1729, 1733, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_46 :
    b6r2b_02ba_odBoxOk 5
      ⟨1733, 1737, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_47 :
    b6r2b_02ba_odBoxOk 5
      ⟨1737, 1741, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_48 :
    b6r2b_02ba_odBoxOk 5
      ⟨1741, 1745, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_49 :
    b6r2b_02ba_odBoxOk 5
      ⟨1745, 1749, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_50 :
    b6r2b_02ba_odBoxOk 5
      ⟨1749, 1753, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_51 :
    b6r2b_02ba_odBoxOk 5
      ⟨1753, 1757, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_52 :
    b6r2b_02ba_odBoxOk 5
      ⟨1757, 1759, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_53 :
    b6r2b_02ba_odBoxOk 5
      ⟨1759, 1761, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_54 :
    b6r2b_02ba_odBoxOk 5
      ⟨1761, 1763, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_55 :
    b6r2b_02ba_odBoxOk 5
      ⟨1763, 1765, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_56 :
    b6r2b_02ba_odBoxOk 5
      ⟨1765, 1767, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_57 :
    b6r2b_02ba_odBoxOk 5
      ⟨1767, 1769, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_58 :
    b6r2b_02ba_odBoxOk 5
      ⟨1769, 1771, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_59 :
    b6r2b_02ba_odBoxOk 5
      ⟨1771, 1773, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_60 :
    b6r2b_02ba_odBoxOk 5
      ⟨1773, 1775, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_61 :
    b6r2b_02ba_odBoxOk 5
      ⟨1775, 1776, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_62 :
    b6r2b_02ba_odBoxOk 5
      ⟨1776, 1777, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_63 :
    b6r2b_02ba_odBoxOk 5
      ⟨1777, 1778, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_64 :
    b6r2b_02ba_odBoxOk 5
      ⟨1778, 1779, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_65 :
    b6r2b_02ba_odBoxOk 5
      ⟨1779, 1781, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_66 :
    b6r2b_02ba_odBoxOk 5
      ⟨1781, 1783, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_67 :
    b6r2b_02ba_odBoxOk 5
      ⟨1783, 1785, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_68 :
    b6r2b_02ba_odBoxOk 5
      ⟨1785, 1787, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_69 :
    b6r2b_02ba_odBoxOk 5
      ⟨1787, 1789, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_70 :
    b6r2b_02ba_odBoxOk 5
      ⟨1789, 1791, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_71 :
    b6r2b_02ba_odBoxOk 5
      ⟨1791, 1793, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_72 :
    b6r2b_02ba_odBoxOk 5
      ⟨1793, 1797, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_73 :
    b6r2b_02ba_odBoxOk 5
      ⟨1797, 1801, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_74 :
    b6r2b_02ba_odBoxOk 5
      ⟨1801, 1805, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_75 :
    b6r2b_02ba_odBoxOk 5
      ⟨1805, 1809, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_76 :
    b6r2b_02ba_odBoxOk 5
      ⟨1809, 1813, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_77 :
    b6r2b_02ba_odBoxOk 5
      ⟨1813, 1817, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_78 :
    b6r2b_02ba_odBoxOk 5
      ⟨1817, 1821, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_79 :
    b6r2b_02ba_odBoxOk 5
      ⟨1821, 1829, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_80 :
    b6r2b_02ba_odBoxOk 5
      ⟨1829, 1837, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_81 :
    b6r2b_02ba_odBoxOk 5
      ⟨1837, 1845, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_82 :
    b6r2b_02ba_odBoxOk 5
      ⟨1845, 1853, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_83 :
    b6r2b_02ba_odBoxOk 5
      ⟨1853, 1861, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_84 :
    b6r2b_02ba_odBoxOk 5
      ⟨1861, 1869, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_85 :
    b6r2b_02ba_odBoxOk 5
      ⟨1869, 1877, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_86 :
    b6r2b_02ba_odBoxOk 5
      ⟨1877, 1893, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_87 :
    b6r2b_02ba_odBoxOk 5
      ⟨1893, 1909, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_88 :
    b6r2b_02ba_odBoxOk 5
      ⟨1909, 1925, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_89 :
    b6r2b_02ba_odBoxOk 5
      ⟨1925, 1941, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_90 :
    b6r2b_02ba_odBoxOk 5
      ⟨1941, 1957, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_91 :
    b6r2b_02ba_odBoxOk 5
      ⟨1957, 1973, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_92 :
    b6r2b_02ba_odBoxOk 5
      ⟨1973, 1989, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_93 :
    b6r2b_02ba_odBoxOk 5
      ⟨1989, 2005, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_94 :
    b6r2b_02ba_odBoxOk 5
      ⟨2005, 2037, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_95 :
    b6r2b_02ba_odBoxOk 5
      ⟨2037, 2069, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_96 :
    b6r2b_02ba_odBoxOk 5
      ⟨2069, 2101, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_97 :
    b6r2b_02ba_odBoxOk 5
      ⟨2101, 2133, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_98 :
    b6r2b_02ba_odBoxOk 5
      ⟨2133, 2165, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_99 :
    b6r2b_02ba_odBoxOk 5
      ⟨2165, 2197, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_100 :
    b6r2b_02ba_odBoxOk 5
      ⟨2197, 2229, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_101 :
    b6r2b_02ba_odBoxOk 5
      ⟨2229, 2261, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_102 :
    b6r2b_02ba_odBoxOk 5
      ⟨2261, 2293, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_103 :
    b6r2b_02ba_odBoxOk 5
      ⟨2293, 2325, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_104 :
    b6r2b_02ba_odBoxOk 5
      ⟨2325, 2389, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_105 :
    b6r2b_02ba_odBoxOk 5
      ⟨2389, 2453, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_106 :
    b6r2b_02ba_odBoxOk 5
      ⟨2453, 2517, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_107 :
    b6r2b_02ba_odBoxOk 5
      ⟨2517, 2581, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_108 :
    b6r2b_02ba_odBoxOk 5
      ⟨2581, 2645, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_109 :
    b6r2b_02ba_odBoxOk 5
      ⟨2645, 2709, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_110 :
    b6r2b_02ba_odBoxOk 5
      ⟨2709, 2773, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_111 :
    b6r2b_02ba_odBoxOk 5
      ⟨2773, 2837, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_112 :
    b6r2b_02ba_odBoxOk 5
      ⟨2837, 2901, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_113 :
    b6r2b_02ba_odBoxOk 5
      ⟨2901, 2965, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_114 :
    b6r2b_02ba_odBoxOk 5
      ⟨2965, 3029, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_115 :
    b6r2b_02ba_odBoxOk 5
      ⟨3029, 3093, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_116 :
    b6r2b_02ba_odBoxOk 5
      ⟨3093, 3157, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_117 :
    b6r2b_02ba_odBoxOk 5
      ⟨3157, 3221, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_118 :
    b6r2b_02ba_odBoxOk 5
      ⟨3221, 3285, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_119 :
    b6r2b_02ba_odBoxOk 5
      ⟨3285, 3413, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_120 :
    b6r2b_02ba_odBoxOk 5
      ⟨3413, 3541, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_121 :
    b6r2b_02ba_odBoxOk 5
      ⟨3541, 3669, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_122 :
    b6r2b_02ba_odBoxOk 5
      ⟨3669, 3797, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_123 :
    b6r2b_02ba_odBoxOk 5
      ⟨3797, 3925, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_124 :
    b6r2b_02ba_odBoxOk 5
      ⟨3925, 4053, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_125 :
    b6r2b_02ba_odBoxOk 5
      ⟨4053, 4181, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_126 :
    b6r2b_02ba_odBoxOk 5
      ⟨4181, 4309, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_127 :
    b6r2b_02ba_odBoxOk 5
      ⟨4309, 4437, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_128 :
    b6r2b_02ba_odBoxOk 5
      ⟨4437, 4565, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_129 :
    b6r2b_02ba_odBoxOk 5
      ⟨4565, 4693, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_130 :
    b6r2b_02ba_odBoxOk 5
      ⟨4693, 4821, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_131 :
    b6r2b_02ba_odBoxOk 5
      ⟨4821, 4949, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_132 :
    b6r2b_02ba_odBoxOk 5
      ⟨4949, 5077, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_133 :
    b6r2b_02ba_odBoxOk 5
      ⟨5077, 5205, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_134 :
    b6r2b_02ba_odBoxOk 5
      ⟨5205, 5461, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_135 :
    b6r2b_02ba_odBoxOk 5
      ⟨5461, 5717, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_136 :
    b6r2b_02ba_odBoxOk 5
      ⟨5717, 5973, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_137 :
    b6r2b_02ba_odBoxOk 5
      ⟨5973, 6229, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_138 :
    b6r2b_02ba_odBoxOk 5
      ⟨6229, 6485, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_139 :
    b6r2b_02ba_odBoxOk 5
      ⟨6485, 6741, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_140 :
    b6r2b_02ba_odBoxOk 5
      ⟨6741, 6997, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_141 :
    b6r2b_02ba_odBoxOk 5
      ⟨6997, 7253, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_142 :
    b6r2b_02ba_odBoxOk 5
      ⟨7253, 7509, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_143 :
    b6r2b_02ba_odBoxOk 5
      ⟨7509, 7765, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_144 :
    b6r2b_02ba_odBoxOk 5
      ⟨7765, 8021, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_145 :
    b6r2b_02ba_odBoxOk 5
      ⟨8021, 8277, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_146 :
    b6r2b_02ba_odBoxOk 5
      ⟨8277, 8789, 256, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_147 :
    b6r2b_02ba_odBoxOk 5
      ⟨8789, 9301, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_148 :
    b6r2b_02ba_odBoxOk 5
      ⟨9301, 9813, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_149 :
    b6r2b_02ba_odBoxOk 5
      ⟨9813, 10325, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_150 :
    b6r2b_02ba_odBoxOk 5
      ⟨10325, 10837, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_151 :
    b6r2b_02ba_odBoxOk 5
      ⟨10837, 11349, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_152 :
    b6r2b_02ba_odBoxOk 5
      ⟨22698, 23637, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_153 :
    b6r2b_02ba_odBoxOk 5
      ⟨23637, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 5
      48 1
      1773 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 5
      48 1
      6 1 (b6r2b_02ba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_59 <|
  hr
private theorem b6r2b_02ba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 5
      48 1
      3413 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 5
      48 1
      1773 256 (b6r2b_02ba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_119 <|
  hr
private theorem b6r2b_02ba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 5
      48 1
      3413 256 b6r2b_02ba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od5_153 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_02ba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 5
      48 1
      6 1 b6r2b_02ba_od5_boxes = true :=
  b6r2b_02ba_od5_ok_s0 <|
  b6r2b_02ba_od5_ok_s1 <|
  b6r2b_02ba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
