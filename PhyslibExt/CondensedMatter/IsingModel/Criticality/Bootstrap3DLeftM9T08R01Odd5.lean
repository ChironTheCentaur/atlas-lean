/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T08R01Core

/-!
# Mixed Odd Chunk 5 for `[0.516938,0.517]x[1.398375,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t08r_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08r_01_od5_0 :
    m9t08r_01_odBoxOk 5
      ⟨96, 97, 16, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_1 :
    m9t08r_01_odBoxOk 5
      ⟨97, 98, 16, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_2 :
    m9t08r_01_odBoxOk 5
      ⟨196, 197, 32, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_3 :
    m9t08r_01_odBoxOk 5
      ⟨197, 198, 32, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_4 :
    m9t08r_01_odBoxOk 5
      ⟨198, 199, 32, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_5 :
    m9t08r_01_odBoxOk 5
      ⟨199, 200, 32, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_6 :
    m9t08r_01_odBoxOk 5
      ⟨200, 201, 32, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_7 :
    m9t08r_01_odBoxOk 5
      ⟨201, 202, 32, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_8 :
    m9t08r_01_odBoxOk 5
      ⟨202, 203, 32, 54, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_9 :
    m9t08r_01_odBoxOk 5
      ⟨406, 407, 64, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_10 :
    m9t08r_01_odBoxOk 5
      ⟨407, 408, 64, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_11 :
    m9t08r_01_odBoxOk 5
      ⟨408, 409, 64, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_12 :
    m9t08r_01_odBoxOk 5
      ⟨409, 410, 64, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_13 :
    m9t08r_01_odBoxOk 5
      ⟨410, 411, 64, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_14 :
    m9t08r_01_odBoxOk 5
      ⟨411, 412, 64, 54, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_15 :
    m9t08r_01_odBoxOk 5
      ⟨412, 413, 64, 54, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_16 :
    m9t08r_01_odBoxOk 5
      ⟨413, 414, 64, 54, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_17 :
    m9t08r_01_odBoxOk 5
      ⟨828, 829, 128, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_18 :
    m9t08r_01_odBoxOk 5
      ⟨829, 830, 128, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_19 :
    m9t08r_01_odBoxOk 5
      ⟨830, 831, 128, 54, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_20 :
    m9t08r_01_odBoxOk 5
      ⟨831, 832, 128, 54, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_21 :
    m9t08r_01_odBoxOk 5
      ⟨832, 833, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_22 :
    m9t08r_01_odBoxOk 5
      ⟨833, 834, 128, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_23 :
    m9t08r_01_odBoxOk 5
      ⟨1668, 1669, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_24 :
    m9t08r_01_odBoxOk 5
      ⟨1669, 1670, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_25 :
    m9t08r_01_odBoxOk 5
      ⟨1670, 1671, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_26 :
    m9t08r_01_odBoxOk 5
      ⟨1671, 1672, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_27 :
    m9t08r_01_odBoxOk 5
      ⟨1672, 1673, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_28 :
    m9t08r_01_odBoxOk 5
      ⟨1673, 1674, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_29 :
    m9t08r_01_odBoxOk 5
      ⟨1674, 1675, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_30 :
    m9t08r_01_odBoxOk 5
      ⟨1675, 1676, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_31 :
    m9t08r_01_odBoxOk 5
      ⟨1676, 1677, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_32 :
    m9t08r_01_odBoxOk 5
      ⟨1677, 1678, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_33 :
    m9t08r_01_odBoxOk 5
      ⟨1678, 1679, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_34 :
    m9t08r_01_odBoxOk 5
      ⟨1679, 1680, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_35 :
    m9t08r_01_odBoxOk 5
      ⟨1680, 1681, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_36 :
    m9t08r_01_odBoxOk 5
      ⟨1681, 1682, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_37 :
    m9t08r_01_odBoxOk 5
      ⟨1682, 1683, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_38 :
    m9t08r_01_odBoxOk 5
      ⟨1683, 1684, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_39 :
    m9t08r_01_odBoxOk 5
      ⟨1684, 1685, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_40 :
    m9t08r_01_odBoxOk 5
      ⟨1685, 1686, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_41 :
    m9t08r_01_odBoxOk 5
      ⟨1686, 1687, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_42 :
    m9t08r_01_odBoxOk 5
      ⟨1687, 1688, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_43 :
    m9t08r_01_odBoxOk 5
      ⟨1688, 1689, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_44 :
    m9t08r_01_odBoxOk 5
      ⟨1689, 1690, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_45 :
    m9t08r_01_odBoxOk 5
      ⟨1690, 1691, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_46 :
    m9t08r_01_odBoxOk 5
      ⟨1691, 1692, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_47 :
    m9t08r_01_odBoxOk 5
      ⟨1692, 1693, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_48 :
    m9t08r_01_odBoxOk 5
      ⟨1693, 1695, 256, 54, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_49 :
    m9t08r_01_odBoxOk 5
      ⟨1695, 1697, 256, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_50 :
    m9t08r_01_odBoxOk 5
      ⟨1697, 1699, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_51 :
    m9t08r_01_odBoxOk 5
      ⟨1699, 1701, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_52 :
    m9t08r_01_odBoxOk 5
      ⟨1701, 1703, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_53 :
    m9t08r_01_odBoxOk 5
      ⟨1703, 1705, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_54 :
    m9t08r_01_odBoxOk 5
      ⟨1705, 1707, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_55 :
    m9t08r_01_odBoxOk 5
      ⟨1707, 1709, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_56 :
    m9t08r_01_odBoxOk 5
      ⟨1709, 1711, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_57 :
    m9t08r_01_odBoxOk 5
      ⟨1711, 1713, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_58 :
    m9t08r_01_odBoxOk 5
      ⟨1713, 1715, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_59 :
    m9t08r_01_odBoxOk 5
      ⟨1715, 1717, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_60 :
    m9t08r_01_odBoxOk 5
      ⟨1717, 1719, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_61 :
    m9t08r_01_odBoxOk 5
      ⟨1719, 1721, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_62 :
    m9t08r_01_odBoxOk 5
      ⟨1721, 1723, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_63 :
    m9t08r_01_odBoxOk 5
      ⟨1723, 1725, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_64 :
    m9t08r_01_odBoxOk 5
      ⟨1725, 1727, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_65 :
    m9t08r_01_odBoxOk 5
      ⟨1727, 1729, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_66 :
    m9t08r_01_odBoxOk 5
      ⟨1729, 1731, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_67 :
    m9t08r_01_odBoxOk 5
      ⟨1731, 1733, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_68 :
    m9t08r_01_odBoxOk 5
      ⟨1733, 1735, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_69 :
    m9t08r_01_odBoxOk 5
      ⟨1735, 1737, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_70 :
    m9t08r_01_odBoxOk 5
      ⟨1737, 1739, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_71 :
    m9t08r_01_odBoxOk 5
      ⟨1739, 1741, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_72 :
    m9t08r_01_odBoxOk 5
      ⟨1741, 1743, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_73 :
    m9t08r_01_odBoxOk 5
      ⟨1743, 1745, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_74 :
    m9t08r_01_odBoxOk 5
      ⟨1745, 1747, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_75 :
    m9t08r_01_odBoxOk 5
      ⟨1747, 1749, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_76 :
    m9t08r_01_odBoxOk 5
      ⟨1749, 1751, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_77 :
    m9t08r_01_odBoxOk 5
      ⟨1751, 1753, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_78 :
    m9t08r_01_odBoxOk 5
      ⟨1753, 1755, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_79 :
    m9t08r_01_odBoxOk 5
      ⟨1755, 1757, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_80 :
    m9t08r_01_odBoxOk 5
      ⟨1757, 1759, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_81 :
    m9t08r_01_odBoxOk 5
      ⟨1759, 1761, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_82 :
    m9t08r_01_odBoxOk 5
      ⟨1761, 1763, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_83 :
    m9t08r_01_odBoxOk 5
      ⟨1763, 1765, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_84 :
    m9t08r_01_odBoxOk 5
      ⟨1765, 1767, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_85 :
    m9t08r_01_odBoxOk 5
      ⟨1767, 1769, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_86 :
    m9t08r_01_odBoxOk 5
      ⟨1769, 1771, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_87 :
    m9t08r_01_odBoxOk 5
      ⟨1771, 1773, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_88 :
    m9t08r_01_odBoxOk 5
      ⟨1773, 1775, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_89 :
    m9t08r_01_odBoxOk 5
      ⟨1775, 1777, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_90 :
    m9t08r_01_odBoxOk 5
      ⟨1777, 1779, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_91 :
    m9t08r_01_odBoxOk 5
      ⟨1779, 1781, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_92 :
    m9t08r_01_odBoxOk 5
      ⟨1781, 1783, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_93 :
    m9t08r_01_odBoxOk 5
      ⟨1783, 1785, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_94 :
    m9t08r_01_odBoxOk 5
      ⟨1785, 1787, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_95 :
    m9t08r_01_odBoxOk 5
      ⟨1787, 1789, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_96 :
    m9t08r_01_odBoxOk 5
      ⟨1789, 1791, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_97 :
    m9t08r_01_odBoxOk 5
      ⟨1791, 1793, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_98 :
    m9t08r_01_odBoxOk 5
      ⟨1793, 1795, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_99 :
    m9t08r_01_odBoxOk 5
      ⟨1795, 1797, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_100 :
    m9t08r_01_odBoxOk 5
      ⟨1797, 1799, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_101 :
    m9t08r_01_odBoxOk 5
      ⟨1799, 1801, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_102 :
    m9t08r_01_odBoxOk 5
      ⟨1801, 1803, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_103 :
    m9t08r_01_odBoxOk 5
      ⟨1803, 1805, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_104 :
    m9t08r_01_odBoxOk 5
      ⟨1805, 1807, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_105 :
    m9t08r_01_odBoxOk 5
      ⟨1807, 1809, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_106 :
    m9t08r_01_odBoxOk 5
      ⟨1809, 1811, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_107 :
    m9t08r_01_odBoxOk 5
      ⟨1811, 1813, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_108 :
    m9t08r_01_odBoxOk 5
      ⟨1813, 1815, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_109 :
    m9t08r_01_odBoxOk 5
      ⟨1815, 1817, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_110 :
    m9t08r_01_odBoxOk 5
      ⟨1817, 1819, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_111 :
    m9t08r_01_odBoxOk 5
      ⟨1819, 1821, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_112 :
    m9t08r_01_odBoxOk 5
      ⟨1821, 1823, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_113 :
    m9t08r_01_odBoxOk 5
      ⟨1823, 1825, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_114 :
    m9t08r_01_odBoxOk 5
      ⟨1825, 1827, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_115 :
    m9t08r_01_odBoxOk 5
      ⟨1827, 1829, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_116 :
    m9t08r_01_odBoxOk 5
      ⟨1829, 1831, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_117 :
    m9t08r_01_odBoxOk 5
      ⟨1831, 1835, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_118 :
    m9t08r_01_odBoxOk 5
      ⟨1835, 1839, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_119 :
    m9t08r_01_odBoxOk 5
      ⟨1839, 1843, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_120 :
    m9t08r_01_odBoxOk 5
      ⟨1843, 1847, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_121 :
    m9t08r_01_odBoxOk 5
      ⟨1847, 1851, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_122 :
    m9t08r_01_odBoxOk 5
      ⟨1851, 1855, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_123 :
    m9t08r_01_odBoxOk 5
      ⟨1855, 1859, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_124 :
    m9t08r_01_odBoxOk 5
      ⟨1859, 1863, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_125 :
    m9t08r_01_odBoxOk 5
      ⟨1863, 1867, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_126 :
    m9t08r_01_odBoxOk 5
      ⟨1867, 1871, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_127 :
    m9t08r_01_odBoxOk 5
      ⟨1871, 1875, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_128 :
    m9t08r_01_odBoxOk 5
      ⟨1875, 1879, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_129 :
    m9t08r_01_odBoxOk 5
      ⟨1879, 1883, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_130 :
    m9t08r_01_odBoxOk 5
      ⟨1883, 1891, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_131 :
    m9t08r_01_odBoxOk 5
      ⟨1891, 1899, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_132 :
    m9t08r_01_odBoxOk 5
      ⟨1899, 1907, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_133 :
    m9t08r_01_odBoxOk 5
      ⟨1907, 1915, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_134 :
    m9t08r_01_odBoxOk 5
      ⟨1915, 1923, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_135 :
    m9t08r_01_odBoxOk 5
      ⟨1923, 1931, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_136 :
    m9t08r_01_odBoxOk 5
      ⟨1931, 1939, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_137 :
    m9t08r_01_odBoxOk 5
      ⟨1939, 1947, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_138 :
    m9t08r_01_odBoxOk 5
      ⟨1947, 1955, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_139 :
    m9t08r_01_odBoxOk 5
      ⟨1955, 1963, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_140 :
    m9t08r_01_odBoxOk 5
      ⟨1963, 1971, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_141 :
    m9t08r_01_odBoxOk 5
      ⟨1971, 1979, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_142 :
    m9t08r_01_odBoxOk 5
      ⟨1979, 1987, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_143 :
    m9t08r_01_odBoxOk 5
      ⟨1987, 1995, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_144 :
    m9t08r_01_odBoxOk 5
      ⟨1995, 2011, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_145 :
    m9t08r_01_odBoxOk 5
      ⟨2011, 2027, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_146 :
    m9t08r_01_odBoxOk 5
      ⟨2027, 2043, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_147 :
    m9t08r_01_odBoxOk 5
      ⟨2043, 2059, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_148 :
    m9t08r_01_odBoxOk 5
      ⟨2059, 2075, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_149 :
    m9t08r_01_odBoxOk 5
      ⟨2075, 2091, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_150 :
    m9t08r_01_odBoxOk 5
      ⟨2091, 2107, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_151 :
    m9t08r_01_odBoxOk 5
      ⟨2107, 2123, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_152 :
    m9t08r_01_odBoxOk 5
      ⟨2123, 2139, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_153 :
    m9t08r_01_odBoxOk 5
      ⟨2139, 2155, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_154 :
    m9t08r_01_odBoxOk 5
      ⟨2155, 2171, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_155 :
    m9t08r_01_odBoxOk 5
      ⟨2171, 2187, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_156 :
    m9t08r_01_odBoxOk 5
      ⟨2187, 2203, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_157 :
    m9t08r_01_odBoxOk 5
      ⟨2203, 2219, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_158 :
    m9t08r_01_odBoxOk 5
      ⟨2219, 2235, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_159 :
    m9t08r_01_odBoxOk 5
      ⟨2235, 2267, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_160 :
    m9t08r_01_odBoxOk 5
      ⟨2267, 2299, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_161 :
    m9t08r_01_odBoxOk 5
      ⟨2299, 2331, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_162 :
    m9t08r_01_odBoxOk 5
      ⟨2331, 2363, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_163 :
    m9t08r_01_odBoxOk 5
      ⟨2363, 2395, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_164 :
    m9t08r_01_odBoxOk 5
      ⟨2395, 2427, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_165 :
    m9t08r_01_odBoxOk 5
      ⟨2427, 2459, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_166 :
    m9t08r_01_odBoxOk 5
      ⟨2459, 2491, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_167 :
    m9t08r_01_odBoxOk 5
      ⟨2491, 2523, 256, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_168 :
    m9t08r_01_odBoxOk 5
      ⟨2523, 2555, 256, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_169 :
    m9t08r_01_odBoxOk 5
      ⟨2555, 2587, 256, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_170 :
    m9t08r_01_odBoxOk 5
      ⟨2587, 2619, 256, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_171 :
    m9t08r_01_odBoxOk 5
      ⟨2619, 2651, 256, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_172 :
    m9t08r_01_odBoxOk 5
      ⟨2651, 2683, 256, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_173 :
    m9t08r_01_odBoxOk 5
      ⟨2683, 2715, 256, 50, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_174 :
    m9t08r_01_odBoxOk 5
      ⟨2715, 2747, 256, 50, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_175 :
    m9t08r_01_odBoxOk 5
      ⟨2747, 2779, 256, 50, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_176 :
    m9t08r_01_odBoxOk 5
      ⟨2779, 2811, 256, 50, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_177 :
    m9t08r_01_odBoxOk 5
      ⟨2811, 2843, 256, 50, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_178 :
    m9t08r_01_odBoxOk 5
      ⟨2843, 2875, 256, 49, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_179 :
    m9t08r_01_odBoxOk 5
      ⟨2875, 2907, 256, 49, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_180 :
    m9t08r_01_odBoxOk 5
      ⟨2907, 2939, 256, 49, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_181 :
    m9t08r_01_odBoxOk 5
      ⟨2939, 2971, 256, 49, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_182 :
    m9t08r_01_odBoxOk 5
      ⟨2971, 3035, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_183 :
    m9t08r_01_odBoxOk 5
      ⟨3035, 3099, 256, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_184 :
    m9t08r_01_odBoxOk 5
      ⟨3099, 3163, 256, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_185 :
    m9t08r_01_odBoxOk 5
      ⟨3163, 3227, 256, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_186 :
    m9t08r_01_odBoxOk 5
      ⟨3227, 3291, 256, 48, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_187 :
    m9t08r_01_odBoxOk 5
      ⟨3291, 3355, 256, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_188 :
    m9t08r_01_odBoxOk 5
      ⟨3355, 3419, 256, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_189 :
    m9t08r_01_odBoxOk 5
      ⟨3419, 3483, 256, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_190 :
    m9t08r_01_odBoxOk 5
      ⟨3483, 3547, 256, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_191 :
    m9t08r_01_odBoxOk 5
      ⟨3547, 3611, 256, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_192 :
    m9t08r_01_odBoxOk 5
      ⟨3611, 3675, 256, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_193 :
    m9t08r_01_odBoxOk 5
      ⟨3675, 3739, 256, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_194 :
    m9t08r_01_odBoxOk 5
      ⟨3739, 3803, 256, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_195 :
    m9t08r_01_odBoxOk 5
      ⟨3803, 3867, 256, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_196 :
    m9t08r_01_odBoxOk 5
      ⟨3867, 3931, 256, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_197 :
    m9t08r_01_odBoxOk 5
      ⟨3931, 3995, 256, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_198 :
    m9t08r_01_odBoxOk 5
      ⟨3995, 4059, 256, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_199 :
    m9t08r_01_odBoxOk 5
      ⟨4059, 4123, 256, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_200 :
    m9t08r_01_odBoxOk 5
      ⟨4123, 4187, 256, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_201 :
    m9t08r_01_odBoxOk 5
      ⟨4187, 4251, 256, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_202 :
    m9t08r_01_odBoxOk 5
      ⟨4251, 4379, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_203 :
    m9t08r_01_odBoxOk 5
      ⟨4379, 4507, 256, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_204 :
    m9t08r_01_odBoxOk 5
      ⟨4507, 4635, 256, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_205 :
    m9t08r_01_odBoxOk 5
      ⟨4635, 4763, 256, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_206 :
    m9t08r_01_odBoxOk 5
      ⟨4763, 4891, 256, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_207 :
    m9t08r_01_odBoxOk 5
      ⟨4891, 5019, 256, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_208 :
    m9t08r_01_odBoxOk 5
      ⟨5019, 5147, 256, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_209 :
    m9t08r_01_odBoxOk 5
      ⟨5147, 5275, 256, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_210 :
    m9t08r_01_odBoxOk 5
      ⟨5275, 5403, 256, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_211 :
    m9t08r_01_odBoxOk 5
      ⟨5403, 5531, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_212 :
    m9t08r_01_odBoxOk 5
      ⟨5531, 5659, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_213 :
    m9t08r_01_odBoxOk 5
      ⟨5659, 5787, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_214 :
    m9t08r_01_odBoxOk 5
      ⟨5787, 5915, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_215 :
    m9t08r_01_odBoxOk 5
      ⟨5915, 6043, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_216 :
    m9t08r_01_odBoxOk 5
      ⟨6043, 6171, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_217 :
    m9t08r_01_odBoxOk 5
      ⟨6171, 6427, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_218 :
    m9t08r_01_odBoxOk 5
      ⟨6427, 6683, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_219 :
    m9t08r_01_odBoxOk 5
      ⟨6683, 6939, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_220 :
    m9t08r_01_odBoxOk 5
      ⟨6939, 7195, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_221 :
    m9t08r_01_odBoxOk 5
      ⟨7195, 7451, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_222 :
    m9t08r_01_odBoxOk 5
      ⟨7451, 7707, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_223 :
    m9t08r_01_odBoxOk 5
      ⟨7707, 7963, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_224 :
    m9t08r_01_odBoxOk 5
      ⟨7963, 8219, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_225 :
    m9t08r_01_odBoxOk 5
      ⟨8219, 8475, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_226 :
    m9t08r_01_odBoxOk 5
      ⟨8475, 8731, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_227 :
    m9t08r_01_odBoxOk 5
      ⟨8731, 8987, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_228 :
    m9t08r_01_odBoxOk 5
      ⟨8987, 9243, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_229 :
    m9t08r_01_odBoxOk 5
      ⟨9243, 9499, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_230 :
    m9t08r_01_odBoxOk 5
      ⟨9499, 10011, 256, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_231 :
    m9t08r_01_odBoxOk 5
      ⟨10011, 10523, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_232 :
    m9t08r_01_odBoxOk 5
      ⟨10523, 11035, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_233 :
    m9t08r_01_odBoxOk 5
      ⟨11035, 11547, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_234 :
    m9t08r_01_odBoxOk 5
      ⟨11547, 12059, 256, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_235 :
    m9t08r_01_odBoxOk 5
      ⟨12059, 12571, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_236 :
    m9t08r_01_odBoxOk 5
      ⟨12571, 13083, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_237 :
    m9t08r_01_odBoxOk 5
      ⟨13083, 13595, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_238 :
    m9t08r_01_odBoxOk 5
      ⟨13595, 14107, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_239 :
    m9t08r_01_odBoxOk 5
      ⟨14107, 14619, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_240 :
    m9t08r_01_odBoxOk 5
      ⟨14619, 15360, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 5
      60 1
      1717 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 5
      60 1
      6 1 (m9t08r_01_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_59 <|
  hr
private theorem m9t08r_01_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 5
      60 1
      1843 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 5
      60 1
      1717 256 (m9t08r_01_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_119 <|
  hr
private theorem m9t08r_01_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 5
      60 1
      2907 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 5
      60 1
      1843 256 (m9t08r_01_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_179 <|
  hr
private theorem m9t08r_01_od5_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 5
      60 1
      14619 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 5
      60 1
      2907 256 (m9t08r_01_od5_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_239 <|
  hr
private theorem m9t08r_01_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 5
      60 1
      14619 256 m9t08r_01_od5_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od5_240 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08r_01_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 5
      60 1
      6 1 m9t08r_01_od5_boxes = true :=
  m9t08r_01_od5_ok_s0 <|
  m9t08r_01_od5_ok_s1 <|
  m9t08r_01_od5_ok_s2 <|
  m9t08r_01_od5_ok_s3 <|
  m9t08r_01_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
