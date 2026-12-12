/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbbCore

/-!
# Mixed Odd Chunk 5 for `[0.51675,0.517]x[1.40025,1.4005]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t09_04bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbb_od5_0 :
    m9t09_04bbb_odBoxOk 5
      ⟨96, 97, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_1 :
    m9t09_04bbb_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_2 :
    m9t09_04bbb_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_3 :
    m9t09_04bbb_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_4 :
    m9t09_04bbb_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_5 :
    m9t09_04bbb_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_6 :
    m9t09_04bbb_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_7 :
    m9t09_04bbb_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_8 :
    m9t09_04bbb_odBoxOk 5
      ⟨202, 203, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_9 :
    m9t09_04bbb_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_10 :
    m9t09_04bbb_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_11 :
    m9t09_04bbb_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_12 :
    m9t09_04bbb_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_13 :
    m9t09_04bbb_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_14 :
    m9t09_04bbb_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_15 :
    m9t09_04bbb_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_16 :
    m9t09_04bbb_odBoxOk 5
      ⟨413, 414, 64, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_17 :
    m9t09_04bbb_odBoxOk 5
      ⟨828, 829, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_18 :
    m9t09_04bbb_odBoxOk 5
      ⟨829, 830, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_19 :
    m9t09_04bbb_odBoxOk 5
      ⟨830, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_20 :
    m9t09_04bbb_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_21 :
    m9t09_04bbb_odBoxOk 5
      ⟨832, 833, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_22 :
    m9t09_04bbb_odBoxOk 5
      ⟨1666, 1667, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_23 :
    m9t09_04bbb_odBoxOk 5
      ⟨1667, 1668, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_24 :
    m9t09_04bbb_odBoxOk 5
      ⟨1668, 1669, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_25 :
    m9t09_04bbb_odBoxOk 5
      ⟨1669, 1670, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_26 :
    m9t09_04bbb_odBoxOk 5
      ⟨1670, 1671, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_27 :
    m9t09_04bbb_odBoxOk 5
      ⟨1671, 1672, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_28 :
    m9t09_04bbb_odBoxOk 5
      ⟨1672, 1673, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_29 :
    m9t09_04bbb_odBoxOk 5
      ⟨1673, 1674, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_30 :
    m9t09_04bbb_odBoxOk 5
      ⟨1674, 1675, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_31 :
    m9t09_04bbb_odBoxOk 5
      ⟨1675, 1676, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_32 :
    m9t09_04bbb_odBoxOk 5
      ⟨1676, 1677, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_33 :
    m9t09_04bbb_odBoxOk 5
      ⟨1677, 1678, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_34 :
    m9t09_04bbb_odBoxOk 5
      ⟨1678, 1679, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_35 :
    m9t09_04bbb_odBoxOk 5
      ⟨1679, 1680, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_36 :
    m9t09_04bbb_odBoxOk 5
      ⟨1680, 1681, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_37 :
    m9t09_04bbb_odBoxOk 5
      ⟨1681, 1682, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_38 :
    m9t09_04bbb_odBoxOk 5
      ⟨1682, 1683, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_39 :
    m9t09_04bbb_odBoxOk 5
      ⟨1683, 1684, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_40 :
    m9t09_04bbb_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_41 :
    m9t09_04bbb_odBoxOk 5
      ⟨1685, 1687, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_42 :
    m9t09_04bbb_odBoxOk 5
      ⟨1687, 1689, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_43 :
    m9t09_04bbb_odBoxOk 5
      ⟨1689, 1691, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_44 :
    m9t09_04bbb_odBoxOk 5
      ⟨1691, 1693, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_45 :
    m9t09_04bbb_odBoxOk 5
      ⟨1693, 1695, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_46 :
    m9t09_04bbb_odBoxOk 5
      ⟨1695, 1697, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_47 :
    m9t09_04bbb_odBoxOk 5
      ⟨1697, 1699, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_48 :
    m9t09_04bbb_odBoxOk 5
      ⟨1699, 1701, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_49 :
    m9t09_04bbb_odBoxOk 5
      ⟨1701, 1703, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_50 :
    m9t09_04bbb_odBoxOk 5
      ⟨1703, 1705, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_51 :
    m9t09_04bbb_odBoxOk 5
      ⟨1705, 1707, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_52 :
    m9t09_04bbb_odBoxOk 5
      ⟨1707, 1709, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_53 :
    m9t09_04bbb_odBoxOk 5
      ⟨1709, 1711, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_54 :
    m9t09_04bbb_odBoxOk 5
      ⟨1711, 1713, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_55 :
    m9t09_04bbb_odBoxOk 5
      ⟨1713, 1715, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_56 :
    m9t09_04bbb_odBoxOk 5
      ⟨1715, 1717, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_57 :
    m9t09_04bbb_odBoxOk 5
      ⟨1717, 1719, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_58 :
    m9t09_04bbb_odBoxOk 5
      ⟨1719, 1721, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_59 :
    m9t09_04bbb_odBoxOk 5
      ⟨1721, 1723, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_60 :
    m9t09_04bbb_odBoxOk 5
      ⟨1723, 1725, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_61 :
    m9t09_04bbb_odBoxOk 5
      ⟨1725, 1727, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_62 :
    m9t09_04bbb_odBoxOk 5
      ⟨1727, 1729, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_63 :
    m9t09_04bbb_odBoxOk 5
      ⟨1729, 1731, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_64 :
    m9t09_04bbb_odBoxOk 5
      ⟨1731, 1735, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_65 :
    m9t09_04bbb_odBoxOk 5
      ⟨1735, 1739, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_66 :
    m9t09_04bbb_odBoxOk 5
      ⟨1739, 1743, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_67 :
    m9t09_04bbb_odBoxOk 5
      ⟨1743, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_68 :
    m9t09_04bbb_odBoxOk 5
      ⟨1747, 1751, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_69 :
    m9t09_04bbb_odBoxOk 5
      ⟨1751, 1755, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_70 :
    m9t09_04bbb_odBoxOk 5
      ⟨1755, 1759, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_71 :
    m9t09_04bbb_odBoxOk 5
      ⟨1759, 1763, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_72 :
    m9t09_04bbb_odBoxOk 5
      ⟨1763, 1767, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_73 :
    m9t09_04bbb_odBoxOk 5
      ⟨1767, 1771, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_74 :
    m9t09_04bbb_odBoxOk 5
      ⟨1771, 1775, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_75 :
    m9t09_04bbb_odBoxOk 5
      ⟨1775, 1779, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_76 :
    m9t09_04bbb_odBoxOk 5
      ⟨1779, 1783, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_77 :
    m9t09_04bbb_odBoxOk 5
      ⟨1783, 1787, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_78 :
    m9t09_04bbb_odBoxOk 5
      ⟨1787, 1791, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_79 :
    m9t09_04bbb_odBoxOk 5
      ⟨1791, 1795, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_80 :
    m9t09_04bbb_odBoxOk 5
      ⟨1795, 1799, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_81 :
    m9t09_04bbb_odBoxOk 5
      ⟨1799, 1803, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_82 :
    m9t09_04bbb_odBoxOk 5
      ⟨1803, 1807, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_83 :
    m9t09_04bbb_odBoxOk 5
      ⟨1807, 1811, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_84 :
    m9t09_04bbb_odBoxOk 5
      ⟨1811, 1815, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_85 :
    m9t09_04bbb_odBoxOk 5
      ⟨1815, 1819, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_86 :
    m9t09_04bbb_odBoxOk 5
      ⟨1819, 1823, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_87 :
    m9t09_04bbb_odBoxOk 5
      ⟨1823, 1827, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_88 :
    m9t09_04bbb_odBoxOk 5
      ⟨1827, 1831, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_89 :
    m9t09_04bbb_odBoxOk 5
      ⟨1831, 1835, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_90 :
    m9t09_04bbb_odBoxOk 5
      ⟨1835, 1839, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_91 :
    m9t09_04bbb_odBoxOk 5
      ⟨1839, 1843, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_92 :
    m9t09_04bbb_odBoxOk 5
      ⟨1843, 1847, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_93 :
    m9t09_04bbb_odBoxOk 5
      ⟨1847, 1851, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_94 :
    m9t09_04bbb_odBoxOk 5
      ⟨1851, 1855, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_95 :
    m9t09_04bbb_odBoxOk 5
      ⟨1855, 1859, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_96 :
    m9t09_04bbb_odBoxOk 5
      ⟨1859, 1863, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_97 :
    m9t09_04bbb_odBoxOk 5
      ⟨1863, 1871, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_98 :
    m9t09_04bbb_odBoxOk 5
      ⟨1871, 1879, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_99 :
    m9t09_04bbb_odBoxOk 5
      ⟨1879, 1887, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_100 :
    m9t09_04bbb_odBoxOk 5
      ⟨1887, 1895, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_101 :
    m9t09_04bbb_odBoxOk 5
      ⟨1895, 1903, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_102 :
    m9t09_04bbb_odBoxOk 5
      ⟨1903, 1911, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_103 :
    m9t09_04bbb_odBoxOk 5
      ⟨1911, 1919, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_104 :
    m9t09_04bbb_odBoxOk 5
      ⟨1919, 1927, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_105 :
    m9t09_04bbb_odBoxOk 5
      ⟨1927, 1935, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_106 :
    m9t09_04bbb_odBoxOk 5
      ⟨1935, 1943, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_107 :
    m9t09_04bbb_odBoxOk 5
      ⟨1943, 1951, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_108 :
    m9t09_04bbb_odBoxOk 5
      ⟨1951, 1959, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_109 :
    m9t09_04bbb_odBoxOk 5
      ⟨1959, 1975, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_110 :
    m9t09_04bbb_odBoxOk 5
      ⟨1975, 1991, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_111 :
    m9t09_04bbb_odBoxOk 5
      ⟨1991, 2007, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_112 :
    m9t09_04bbb_odBoxOk 5
      ⟨2007, 2023, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_113 :
    m9t09_04bbb_odBoxOk 5
      ⟨2023, 2039, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_114 :
    m9t09_04bbb_odBoxOk 5
      ⟨2039, 2055, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_115 :
    m9t09_04bbb_odBoxOk 5
      ⟨2055, 2071, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_116 :
    m9t09_04bbb_odBoxOk 5
      ⟨2071, 2087, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_117 :
    m9t09_04bbb_odBoxOk 5
      ⟨2087, 2103, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_118 :
    m9t09_04bbb_odBoxOk 5
      ⟨2103, 2119, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_119 :
    m9t09_04bbb_odBoxOk 5
      ⟨2119, 2135, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_120 :
    m9t09_04bbb_odBoxOk 5
      ⟨2135, 2151, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_121 :
    m9t09_04bbb_odBoxOk 5
      ⟨2151, 2167, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_122 :
    m9t09_04bbb_odBoxOk 5
      ⟨2167, 2199, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_123 :
    m9t09_04bbb_odBoxOk 5
      ⟨2199, 2231, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_124 :
    m9t09_04bbb_odBoxOk 5
      ⟨2231, 2263, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_125 :
    m9t09_04bbb_odBoxOk 5
      ⟨2263, 2295, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_126 :
    m9t09_04bbb_odBoxOk 5
      ⟨2295, 2327, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_127 :
    m9t09_04bbb_odBoxOk 5
      ⟨2327, 2359, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_128 :
    m9t09_04bbb_odBoxOk 5
      ⟨2359, 2391, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_129 :
    m9t09_04bbb_odBoxOk 5
      ⟨2391, 2423, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_130 :
    m9t09_04bbb_odBoxOk 5
      ⟨2423, 2455, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_131 :
    m9t09_04bbb_odBoxOk 5
      ⟨2455, 2487, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_132 :
    m9t09_04bbb_odBoxOk 5
      ⟨2487, 2519, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_133 :
    m9t09_04bbb_odBoxOk 5
      ⟨2519, 2551, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_134 :
    m9t09_04bbb_odBoxOk 5
      ⟨2551, 2583, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_135 :
    m9t09_04bbb_odBoxOk 5
      ⟨2583, 2615, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_136 :
    m9t09_04bbb_odBoxOk 5
      ⟨2615, 2647, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_137 :
    m9t09_04bbb_odBoxOk 5
      ⟨2647, 2679, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_138 :
    m9t09_04bbb_odBoxOk 5
      ⟨2679, 2711, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_139 :
    m9t09_04bbb_odBoxOk 5
      ⟨2711, 2775, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_140 :
    m9t09_04bbb_odBoxOk 5
      ⟨2775, 2839, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_141 :
    m9t09_04bbb_odBoxOk 5
      ⟨2839, 2903, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_142 :
    m9t09_04bbb_odBoxOk 5
      ⟨2903, 2967, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_143 :
    m9t09_04bbb_odBoxOk 5
      ⟨2967, 3031, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_144 :
    m9t09_04bbb_odBoxOk 5
      ⟨3031, 3095, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_145 :
    m9t09_04bbb_odBoxOk 5
      ⟨3095, 3159, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_146 :
    m9t09_04bbb_odBoxOk 5
      ⟨3159, 3223, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_147 :
    m9t09_04bbb_odBoxOk 5
      ⟨3223, 3287, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_148 :
    m9t09_04bbb_odBoxOk 5
      ⟨3287, 3351, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_149 :
    m9t09_04bbb_odBoxOk 5
      ⟨3351, 3415, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_150 :
    m9t09_04bbb_odBoxOk 5
      ⟨3415, 3479, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_151 :
    m9t09_04bbb_odBoxOk 5
      ⟨3479, 3543, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_152 :
    m9t09_04bbb_odBoxOk 5
      ⟨3543, 3607, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_153 :
    m9t09_04bbb_odBoxOk 5
      ⟨3607, 3671, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_154 :
    m9t09_04bbb_odBoxOk 5
      ⟨3671, 3735, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_155 :
    m9t09_04bbb_odBoxOk 5
      ⟨3735, 3799, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_156 :
    m9t09_04bbb_odBoxOk 5
      ⟨3799, 3863, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_157 :
    m9t09_04bbb_odBoxOk 5
      ⟨3863, 3927, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_158 :
    m9t09_04bbb_odBoxOk 5
      ⟨3927, 4055, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_159 :
    m9t09_04bbb_odBoxOk 5
      ⟨4055, 4183, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_160 :
    m9t09_04bbb_odBoxOk 5
      ⟨4183, 4311, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_161 :
    m9t09_04bbb_odBoxOk 5
      ⟨4311, 4439, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_162 :
    m9t09_04bbb_odBoxOk 5
      ⟨4439, 4567, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_163 :
    m9t09_04bbb_odBoxOk 5
      ⟨4567, 4695, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_164 :
    m9t09_04bbb_odBoxOk 5
      ⟨4695, 4823, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_165 :
    m9t09_04bbb_odBoxOk 5
      ⟨4823, 4951, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_166 :
    m9t09_04bbb_odBoxOk 5
      ⟨4951, 5079, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_167 :
    m9t09_04bbb_odBoxOk 5
      ⟨5079, 5207, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_168 :
    m9t09_04bbb_odBoxOk 5
      ⟨5207, 5335, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_169 :
    m9t09_04bbb_odBoxOk 5
      ⟨5335, 5463, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_170 :
    m9t09_04bbb_odBoxOk 5
      ⟨5463, 5591, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_171 :
    m9t09_04bbb_odBoxOk 5
      ⟨5591, 5719, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_172 :
    m9t09_04bbb_odBoxOk 5
      ⟨5719, 5975, 256, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_173 :
    m9t09_04bbb_odBoxOk 5
      ⟨5975, 6231, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_174 :
    m9t09_04bbb_odBoxOk 5
      ⟨6231, 6487, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_175 :
    m9t09_04bbb_odBoxOk 5
      ⟨6487, 6743, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_176 :
    m9t09_04bbb_odBoxOk 5
      ⟨6743, 6999, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_177 :
    m9t09_04bbb_odBoxOk 5
      ⟨6999, 7255, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_178 :
    m9t09_04bbb_odBoxOk 5
      ⟨7255, 7511, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_179 :
    m9t09_04bbb_odBoxOk 5
      ⟨7511, 7767, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_180 :
    m9t09_04bbb_odBoxOk 5
      ⟨7767, 8023, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_181 :
    m9t09_04bbb_odBoxOk 5
      ⟨8023, 8279, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_182 :
    m9t09_04bbb_odBoxOk 5
      ⟨8279, 8535, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_183 :
    m9t09_04bbb_odBoxOk 5
      ⟨8535, 8791, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_184 :
    m9t09_04bbb_odBoxOk 5
      ⟨8791, 9047, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_185 :
    m9t09_04bbb_odBoxOk 5
      ⟨9047, 9303, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_186 :
    m9t09_04bbb_odBoxOk 5
      ⟨9303, 9815, 256, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_187 :
    m9t09_04bbb_odBoxOk 5
      ⟨9815, 10327, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_188 :
    m9t09_04bbb_odBoxOk 5
      ⟨10327, 10839, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_189 :
    m9t09_04bbb_odBoxOk 5
      ⟨10839, 11351, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_190 :
    m9t09_04bbb_odBoxOk 5
      ⟨22702, 23639, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_191 :
    m9t09_04bbb_odBoxOk 5
      ⟨23639, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbb_pPos m9t09_04bbb_pNeg m9t09_04bbb_pPosCol m9t09_04bbb_pNegCol
      2067 2068 5601 5602 4000 5
      48 1
      1723 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbb_pPos m9t09_04bbb_pNeg m9t09_04bbb_pPosCol m9t09_04bbb_pNegCol
      2067 2068 5601 5602 4000 5
      48 1
      6 1 (m9t09_04bbb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_59 <|
  hr
private theorem m9t09_04bbb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbb_pPos m9t09_04bbb_pNeg m9t09_04bbb_pPosCol m9t09_04bbb_pNegCol
      2067 2068 5601 5602 4000 5
      48 1
      2135 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbb_pPos m9t09_04bbb_pNeg m9t09_04bbb_pPosCol m9t09_04bbb_pNegCol
      2067 2068 5601 5602 4000 5
      48 1
      1723 256 (m9t09_04bbb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_119 <|
  hr
private theorem m9t09_04bbb_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbb_pPos m9t09_04bbb_pNeg m9t09_04bbb_pPosCol m9t09_04bbb_pNegCol
      2067 2068 5601 5602 4000 5
      48 1
      7767 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbb_pPos m9t09_04bbb_pNeg m9t09_04bbb_pPosCol m9t09_04bbb_pNegCol
      2067 2068 5601 5602 4000 5
      48 1
      2135 256 (m9t09_04bbb_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_179 <|
  hr
private theorem m9t09_04bbb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbb_pPos m9t09_04bbb_pNeg m9t09_04bbb_pPosCol m9t09_04bbb_pNegCol
      2067 2068 5601 5602 4000 5
      48 1
      7767 256 m9t09_04bbb_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbb_od5_191 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04bbb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbb_pPos m9t09_04bbb_pNeg m9t09_04bbb_pPosCol m9t09_04bbb_pNegCol
      2067 2068 5601 5602 4000 5
      48 1
      6 1 m9t09_04bbb_od5_boxes = true :=
  m9t09_04bbb_od5_ok_s0 <|
  m9t09_04bbb_od5_ok_s1 <|
  m9t09_04bbb_od5_ok_s2 <|
  m9t09_04bbb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
