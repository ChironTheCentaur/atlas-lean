/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ06bCore

/-!
# Mixed Odd Chunk 5 for `[0.517525,0.5177]x[1.396,1.3962]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6rq_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_06b_od5_0 :
    b6rq_06b_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_1 :
    b6rq_06b_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_2 :
    b6rq_06b_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_3 :
    b6rq_06b_odBoxOk 5
      ⟨99, 100, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_4 :
    b6rq_06b_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_5 :
    b6rq_06b_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_6 :
    b6rq_06b_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_7 :
    b6rq_06b_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_8 :
    b6rq_06b_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_9 :
    b6rq_06b_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_10 :
    b6rq_06b_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_11 :
    b6rq_06b_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_12 :
    b6rq_06b_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_13 :
    b6rq_06b_odBoxOk 5
      ⟨413, 414, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_14 :
    b6rq_06b_odBoxOk 5
      ⟨414, 415, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_15 :
    b6rq_06b_odBoxOk 5
      ⟨830, 831, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_16 :
    b6rq_06b_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_17 :
    b6rq_06b_odBoxOk 5
      ⟨832, 833, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_18 :
    b6rq_06b_odBoxOk 5
      ⟨1666, 1667, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_19 :
    b6rq_06b_odBoxOk 5
      ⟨1667, 1668, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_20 :
    b6rq_06b_odBoxOk 5
      ⟨1668, 1669, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_21 :
    b6rq_06b_odBoxOk 5
      ⟨1669, 1670, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_22 :
    b6rq_06b_odBoxOk 5
      ⟨1670, 1671, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_23 :
    b6rq_06b_odBoxOk 5
      ⟨1671, 1672, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_24 :
    b6rq_06b_odBoxOk 5
      ⟨1672, 1673, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_25 :
    b6rq_06b_odBoxOk 5
      ⟨1673, 1674, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_26 :
    b6rq_06b_odBoxOk 5
      ⟨1674, 1675, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_27 :
    b6rq_06b_odBoxOk 5
      ⟨1675, 1676, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_28 :
    b6rq_06b_odBoxOk 5
      ⟨1676, 1677, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_29 :
    b6rq_06b_odBoxOk 5
      ⟨1677, 1678, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_30 :
    b6rq_06b_odBoxOk 5
      ⟨1678, 1679, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_31 :
    b6rq_06b_odBoxOk 5
      ⟨1679, 1680, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_32 :
    b6rq_06b_odBoxOk 5
      ⟨1680, 1681, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_33 :
    b6rq_06b_odBoxOk 5
      ⟨1681, 1682, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_34 :
    b6rq_06b_odBoxOk 5
      ⟨1682, 1683, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_35 :
    b6rq_06b_odBoxOk 5
      ⟨1683, 1685, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_36 :
    b6rq_06b_odBoxOk 5
      ⟨1685, 1687, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_37 :
    b6rq_06b_odBoxOk 5
      ⟨1687, 1689, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_38 :
    b6rq_06b_odBoxOk 5
      ⟨1689, 1691, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_39 :
    b6rq_06b_odBoxOk 5
      ⟨1691, 1693, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_40 :
    b6rq_06b_odBoxOk 5
      ⟨1693, 1695, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_41 :
    b6rq_06b_odBoxOk 5
      ⟨1695, 1697, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_42 :
    b6rq_06b_odBoxOk 5
      ⟨1697, 1699, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_43 :
    b6rq_06b_odBoxOk 5
      ⟨1699, 1701, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_44 :
    b6rq_06b_odBoxOk 5
      ⟨1701, 1703, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_45 :
    b6rq_06b_odBoxOk 5
      ⟨1703, 1705, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_46 :
    b6rq_06b_odBoxOk 5
      ⟨1705, 1707, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_47 :
    b6rq_06b_odBoxOk 5
      ⟨1707, 1709, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_48 :
    b6rq_06b_odBoxOk 5
      ⟨1709, 1711, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_49 :
    b6rq_06b_odBoxOk 5
      ⟨1711, 1713, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_50 :
    b6rq_06b_odBoxOk 5
      ⟨1713, 1715, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_51 :
    b6rq_06b_odBoxOk 5
      ⟨1715, 1719, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_52 :
    b6rq_06b_odBoxOk 5
      ⟨1719, 1723, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_53 :
    b6rq_06b_odBoxOk 5
      ⟨1723, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_54 :
    b6rq_06b_odBoxOk 5
      ⟨1727, 1731, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_55 :
    b6rq_06b_odBoxOk 5
      ⟨1731, 1735, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_56 :
    b6rq_06b_odBoxOk 5
      ⟨1735, 1739, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_57 :
    b6rq_06b_odBoxOk 5
      ⟨1739, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_58 :
    b6rq_06b_odBoxOk 5
      ⟨1743, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_59 :
    b6rq_06b_odBoxOk 5
      ⟨1747, 1751, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_60 :
    b6rq_06b_odBoxOk 5
      ⟨1751, 1753, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_61 :
    b6rq_06b_odBoxOk 5
      ⟨1753, 1755, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_62 :
    b6rq_06b_odBoxOk 5
      ⟨1755, 1757, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_63 :
    b6rq_06b_odBoxOk 5
      ⟨1757, 1759, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_64 :
    b6rq_06b_odBoxOk 5
      ⟨1759, 1761, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_65 :
    b6rq_06b_odBoxOk 5
      ⟨1761, 1763, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_66 :
    b6rq_06b_odBoxOk 5
      ⟨1763, 1765, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_67 :
    b6rq_06b_odBoxOk 5
      ⟨1765, 1767, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_68 :
    b6rq_06b_odBoxOk 5
      ⟨1767, 1769, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_69 :
    b6rq_06b_odBoxOk 5
      ⟨1769, 1771, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_70 :
    b6rq_06b_odBoxOk 5
      ⟨1771, 1773, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_71 :
    b6rq_06b_odBoxOk 5
      ⟨1773, 1775, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_72 :
    b6rq_06b_odBoxOk 5
      ⟨1775, 1777, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_73 :
    b6rq_06b_odBoxOk 5
      ⟨1777, 1779, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_74 :
    b6rq_06b_odBoxOk 5
      ⟨1779, 1781, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_75 :
    b6rq_06b_odBoxOk 5
      ⟨1781, 1783, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_76 :
    b6rq_06b_odBoxOk 5
      ⟨1783, 1785, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_77 :
    b6rq_06b_odBoxOk 5
      ⟨1785, 1787, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_78 :
    b6rq_06b_odBoxOk 5
      ⟨1787, 1789, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_79 :
    b6rq_06b_odBoxOk 5
      ⟨1789, 1791, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_80 :
    b6rq_06b_odBoxOk 5
      ⟨1791, 1793, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_81 :
    b6rq_06b_odBoxOk 5
      ⟨1793, 1795, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_82 :
    b6rq_06b_odBoxOk 5
      ⟨1795, 1797, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_83 :
    b6rq_06b_odBoxOk 5
      ⟨1797, 1799, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_84 :
    b6rq_06b_odBoxOk 5
      ⟨1799, 1801, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_85 :
    b6rq_06b_odBoxOk 5
      ⟨1801, 1803, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_86 :
    b6rq_06b_odBoxOk 5
      ⟨1803, 1805, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_87 :
    b6rq_06b_odBoxOk 5
      ⟨1805, 1807, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_88 :
    b6rq_06b_odBoxOk 5
      ⟨1807, 1809, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_89 :
    b6rq_06b_odBoxOk 5
      ⟨1809, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_90 :
    b6rq_06b_odBoxOk 5
      ⟨1811, 1815, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_91 :
    b6rq_06b_odBoxOk 5
      ⟨1815, 1819, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_92 :
    b6rq_06b_odBoxOk 5
      ⟨1819, 1823, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_93 :
    b6rq_06b_odBoxOk 5
      ⟨1823, 1827, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_94 :
    b6rq_06b_odBoxOk 5
      ⟨1827, 1831, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_95 :
    b6rq_06b_odBoxOk 5
      ⟨1831, 1835, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_96 :
    b6rq_06b_odBoxOk 5
      ⟨1835, 1839, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_97 :
    b6rq_06b_odBoxOk 5
      ⟨1839, 1843, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_98 :
    b6rq_06b_odBoxOk 5
      ⟨1843, 1847, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_99 :
    b6rq_06b_odBoxOk 5
      ⟨1847, 1855, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_100 :
    b6rq_06b_odBoxOk 5
      ⟨1855, 1863, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_101 :
    b6rq_06b_odBoxOk 5
      ⟨1863, 1871, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_102 :
    b6rq_06b_odBoxOk 5
      ⟨1871, 1879, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_103 :
    b6rq_06b_odBoxOk 5
      ⟨1879, 1887, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_104 :
    b6rq_06b_odBoxOk 5
      ⟨1887, 1895, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_105 :
    b6rq_06b_odBoxOk 5
      ⟨1895, 1903, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_106 :
    b6rq_06b_odBoxOk 5
      ⟨1903, 1911, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_107 :
    b6rq_06b_odBoxOk 5
      ⟨1911, 1927, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_108 :
    b6rq_06b_odBoxOk 5
      ⟨1927, 1943, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_109 :
    b6rq_06b_odBoxOk 5
      ⟨1943, 1959, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_110 :
    b6rq_06b_odBoxOk 5
      ⟨1959, 1975, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_111 :
    b6rq_06b_odBoxOk 5
      ⟨1975, 1991, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_112 :
    b6rq_06b_odBoxOk 5
      ⟨1991, 2007, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_113 :
    b6rq_06b_odBoxOk 5
      ⟨2007, 2023, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_114 :
    b6rq_06b_odBoxOk 5
      ⟨2023, 2039, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_115 :
    b6rq_06b_odBoxOk 5
      ⟨2039, 2055, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_116 :
    b6rq_06b_odBoxOk 5
      ⟨2055, 2087, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_117 :
    b6rq_06b_odBoxOk 5
      ⟨2087, 2119, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_118 :
    b6rq_06b_odBoxOk 5
      ⟨2119, 2151, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_119 :
    b6rq_06b_odBoxOk 5
      ⟨2151, 2183, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_120 :
    b6rq_06b_odBoxOk 5
      ⟨2183, 2215, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_121 :
    b6rq_06b_odBoxOk 5
      ⟨2215, 2247, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_122 :
    b6rq_06b_odBoxOk 5
      ⟨2247, 2279, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_123 :
    b6rq_06b_odBoxOk 5
      ⟨2279, 2311, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_124 :
    b6rq_06b_odBoxOk 5
      ⟨2311, 2343, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_125 :
    b6rq_06b_odBoxOk 5
      ⟨2343, 2375, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_126 :
    b6rq_06b_odBoxOk 5
      ⟨2375, 2439, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_127 :
    b6rq_06b_odBoxOk 5
      ⟨2439, 2503, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_128 :
    b6rq_06b_odBoxOk 5
      ⟨2503, 2567, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_129 :
    b6rq_06b_odBoxOk 5
      ⟨2567, 2631, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_130 :
    b6rq_06b_odBoxOk 5
      ⟨2631, 2695, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_131 :
    b6rq_06b_odBoxOk 5
      ⟨2695, 2759, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_132 :
    b6rq_06b_odBoxOk 5
      ⟨2759, 2823, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_133 :
    b6rq_06b_odBoxOk 5
      ⟨2823, 2887, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_134 :
    b6rq_06b_odBoxOk 5
      ⟨2887, 2951, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_135 :
    b6rq_06b_odBoxOk 5
      ⟨2951, 3015, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_136 :
    b6rq_06b_odBoxOk 5
      ⟨3015, 3079, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_137 :
    b6rq_06b_odBoxOk 5
      ⟨3079, 3143, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_138 :
    b6rq_06b_odBoxOk 5
      ⟨3143, 3207, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_139 :
    b6rq_06b_odBoxOk 5
      ⟨3207, 3271, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_140 :
    b6rq_06b_odBoxOk 5
      ⟨3271, 3399, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_141 :
    b6rq_06b_odBoxOk 5
      ⟨3399, 3527, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_142 :
    b6rq_06b_odBoxOk 5
      ⟨3527, 3655, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_143 :
    b6rq_06b_odBoxOk 5
      ⟨3655, 3783, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_144 :
    b6rq_06b_odBoxOk 5
      ⟨3783, 3911, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_145 :
    b6rq_06b_odBoxOk 5
      ⟨3911, 4039, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_146 :
    b6rq_06b_odBoxOk 5
      ⟨4039, 4167, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_147 :
    b6rq_06b_odBoxOk 5
      ⟨4167, 4295, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_148 :
    b6rq_06b_odBoxOk 5
      ⟨4295, 4423, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_149 :
    b6rq_06b_odBoxOk 5
      ⟨4423, 4551, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_150 :
    b6rq_06b_odBoxOk 5
      ⟨4551, 4679, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_151 :
    b6rq_06b_odBoxOk 5
      ⟨4679, 4807, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_152 :
    b6rq_06b_odBoxOk 5
      ⟨4807, 4935, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_153 :
    b6rq_06b_odBoxOk 5
      ⟨4935, 5063, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_154 :
    b6rq_06b_odBoxOk 5
      ⟨5063, 5191, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_155 :
    b6rq_06b_odBoxOk 5
      ⟨5191, 5319, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_156 :
    b6rq_06b_odBoxOk 5
      ⟨5319, 5575, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_157 :
    b6rq_06b_odBoxOk 5
      ⟨5575, 5831, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_158 :
    b6rq_06b_odBoxOk 5
      ⟨5831, 6087, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_159 :
    b6rq_06b_odBoxOk 5
      ⟨6087, 6343, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_160 :
    b6rq_06b_odBoxOk 5
      ⟨6343, 6599, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_161 :
    b6rq_06b_odBoxOk 5
      ⟨6599, 6855, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_162 :
    b6rq_06b_odBoxOk 5
      ⟨6855, 7111, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_163 :
    b6rq_06b_odBoxOk 5
      ⟨7111, 7367, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_164 :
    b6rq_06b_odBoxOk 5
      ⟨7367, 7623, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_165 :
    b6rq_06b_odBoxOk 5
      ⟨7623, 7879, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_166 :
    b6rq_06b_odBoxOk 5
      ⟨7879, 8135, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_167 :
    b6rq_06b_odBoxOk 5
      ⟨8135, 8391, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_168 :
    b6rq_06b_odBoxOk 5
      ⟨8391, 8647, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_169 :
    b6rq_06b_odBoxOk 5
      ⟨8647, 8903, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_170 :
    b6rq_06b_odBoxOk 5
      ⟨8903, 9159, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_171 :
    b6rq_06b_odBoxOk 5
      ⟨9159, 9671, 256, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_172 :
    b6rq_06b_odBoxOk 5
      ⟨9671, 10183, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_173 :
    b6rq_06b_odBoxOk 5
      ⟨10183, 10695, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_174 :
    b6rq_06b_odBoxOk 5
      ⟨10695, 11207, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_175 :
    b6rq_06b_odBoxOk 5
      ⟨11207, 11719, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_176 :
    b6rq_06b_odBoxOk 5
      ⟨11719, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 5
      48 1
      1751 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 5
      48 1
      6 1 (b6rq_06b_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_59 <|
  hr
private theorem b6rq_06b_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 5
      48 1
      2183 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 5
      48 1
      1751 256 (b6rq_06b_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_119 <|
  hr
private theorem b6rq_06b_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 5
      48 1
      2183 256 b6rq_06b_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od5_176 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_06b_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 5
      48 1
      6 1 b6rq_06b_od5_boxes = true :=
  b6rq_06b_od5_ok_s0 <|
  b6rq_06b_od5_ok_s1 <|
  b6rq_06b_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
