/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbaaCore

/-!
# Mixed Odd Chunk 5 for `[0.518225,0.518312]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r1_02bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02bbaa_od5_0 :
    b6r1_02bbaa_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_1 :
    b6r1_02bbaa_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_2 :
    b6r1_02bbaa_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_3 :
    b6r1_02bbaa_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_4 :
    b6r1_02bbaa_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_5 :
    b6r1_02bbaa_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_6 :
    b6r1_02bbaa_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_7 :
    b6r1_02bbaa_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_8 :
    b6r1_02bbaa_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_9 :
    b6r1_02bbaa_odBoxOk 5
      ⟨204, 205, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_10 :
    b6r1_02bbaa_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_11 :
    b6r1_02bbaa_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_12 :
    b6r1_02bbaa_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_13 :
    b6r1_02bbaa_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_14 :
    b6r1_02bbaa_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_15 :
    b6r1_02bbaa_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_16 :
    b6r1_02bbaa_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_17 :
    b6r1_02bbaa_odBoxOk 5
      ⟨833, 834, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_18 :
    b6r1_02bbaa_odBoxOk 5
      ⟨834, 835, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_19 :
    b6r1_02bbaa_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_20 :
    b6r1_02bbaa_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_21 :
    b6r1_02bbaa_odBoxOk 5
      ⟨837, 838, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_22 :
    b6r1_02bbaa_odBoxOk 5
      ⟨838, 839, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_23 :
    b6r1_02bbaa_odBoxOk 5
      ⟨839, 840, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_24 :
    b6r1_02bbaa_odBoxOk 5
      ⟨840, 841, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_25 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1682, 1683, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_26 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1683, 1684, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_27 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_28 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1685, 1686, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_29 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1686, 1687, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_30 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1687, 1688, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_31 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1688, 1689, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_32 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1689, 1690, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_33 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1690, 1691, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_34 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1691, 1692, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_35 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1692, 1693, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_36 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1693, 1694, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_37 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1694, 1695, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_38 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1695, 1696, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_39 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1696, 1697, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_40 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1697, 1698, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_41 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1698, 1699, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_42 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1699, 1700, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_43 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1700, 1701, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_44 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1701, 1702, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_45 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1702, 1703, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_46 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1703, 1704, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_47 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1704, 1705, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_48 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1705, 1706, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_49 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1706, 1707, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_50 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1707, 1709, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_51 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1709, 1711, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_52 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1711, 1713, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_53 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1713, 1715, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_54 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1715, 1717, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_55 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1717, 1719, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_56 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1719, 1721, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_57 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1721, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_58 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1723, 1725, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_59 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1725, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_60 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1727, 1729, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_61 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1729, 1731, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_62 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1731, 1733, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_63 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1733, 1735, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_64 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1735, 1737, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_65 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1737, 1739, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_66 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1739, 1741, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_67 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1741, 1743, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_68 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1743, 1745, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_69 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1745, 1747, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_70 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1747, 1749, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_71 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1749, 1751, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_72 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1751, 1753, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_73 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1753, 1755, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_74 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1755, 1757, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_75 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1757, 1759, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_76 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1759, 1761, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_77 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1761, 1763, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_78 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1763, 1765, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_79 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1765, 1767, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_80 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1767, 1769, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_81 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1769, 1771, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_82 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1771, 1773, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_83 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1773, 1775, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_84 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1775, 1777, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_85 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1777, 1779, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_86 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1779, 1781, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_87 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1781, 1783, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_88 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1783, 1785, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_89 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1785, 1787, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_90 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1787, 1789, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_91 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1789, 1791, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_92 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1791, 1793, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_93 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1793, 1795, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_94 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1795, 1797, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_95 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1797, 1799, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_96 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1799, 1801, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_97 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1801, 1803, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_98 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1803, 1805, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_99 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1805, 1807, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_100 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1807, 1809, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_101 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1809, 1811, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_102 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1811, 1813, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_103 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1813, 1815, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_104 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1815, 1817, 256, 41, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_105 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1817, 1818, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_106 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1818, 1819, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_107 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1819, 1820, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_108 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1820, 1821, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_109 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1821, 1822, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_110 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1822, 1823, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_111 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1823, 1824, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_112 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1824, 1825, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_113 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1825, 1826, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_114 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1826, 1827, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_115 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1827, 1828, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_116 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1828, 1829, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_117 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1829, 1831, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_118 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1831, 1833, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_119 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1833, 1835, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_120 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1835, 1837, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_121 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1837, 1839, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_122 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1839, 1841, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_123 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1841, 1843, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_124 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1843, 1845, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_125 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1845, 1847, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_126 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1847, 1849, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_127 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1849, 1851, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_128 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1851, 1853, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_129 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1853, 1855, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_130 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1855, 1857, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_131 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1857, 1859, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_132 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1859, 1863, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_133 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1863, 1867, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_134 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1867, 1871, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_135 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1871, 1875, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_136 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1875, 1879, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_137 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1879, 1883, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_138 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1883, 1887, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_139 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1887, 1891, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_140 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1891, 1895, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_141 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1895, 1899, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_142 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1899, 1903, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_143 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1903, 1907, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_144 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1907, 1911, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_145 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1911, 1919, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_146 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1919, 1927, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_147 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1927, 1935, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_148 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1935, 1943, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_149 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1943, 1951, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_150 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1951, 1959, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_151 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1959, 1967, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_152 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1967, 1975, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_153 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1975, 1983, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_154 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1983, 1991, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_155 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1991, 1999, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_156 :
    b6r1_02bbaa_odBoxOk 5
      ⟨1999, 2007, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_157 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2007, 2015, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_158 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2015, 2023, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_159 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2023, 2031, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_160 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2031, 2047, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_161 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2047, 2063, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_162 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2063, 2079, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_163 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2079, 2095, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_164 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2095, 2111, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_165 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2111, 2127, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_166 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2127, 2143, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_167 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2143, 2159, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_168 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2159, 2175, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_169 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2175, 2191, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_170 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2191, 2207, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_171 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2207, 2223, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_172 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2223, 2239, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_173 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2239, 2255, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_174 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2255, 2271, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_175 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2271, 2287, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_176 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2287, 2303, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_177 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2303, 2335, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_178 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2335, 2367, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_179 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2367, 2399, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_180 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2399, 2431, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_181 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2431, 2463, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_182 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2463, 2495, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_183 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2495, 2527, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_184 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2527, 2559, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_185 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2559, 2591, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_186 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2591, 2623, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_187 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2623, 2655, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_188 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2655, 2687, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_189 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2687, 2719, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_190 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2719, 2751, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_191 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2751, 2783, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_192 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2783, 2815, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_193 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2815, 2847, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_194 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2847, 2879, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_195 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2879, 2911, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_196 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2911, 2943, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_197 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2943, 2975, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_198 :
    b6r1_02bbaa_odBoxOk 5
      ⟨2975, 3007, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_199 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3007, 3039, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_200 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3039, 3071, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_201 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3071, 3103, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_202 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3103, 3135, 256, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_203 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3135, 3199, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_204 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3199, 3263, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_205 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3263, 3327, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_206 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3327, 3391, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_207 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3391, 3455, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_208 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3455, 3519, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_209 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3519, 3583, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_210 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3583, 3647, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_211 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3647, 3711, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_212 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3711, 3775, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_213 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3775, 3839, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_214 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3839, 3903, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_215 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3903, 3967, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_216 :
    b6r1_02bbaa_odBoxOk 5
      ⟨3967, 4031, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_217 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4031, 4095, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_218 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4095, 4159, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_219 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4159, 4223, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_220 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4223, 4287, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_221 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4287, 4351, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_222 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4351, 4415, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_223 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4415, 4479, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_224 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4479, 4543, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_225 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4543, 4671, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_226 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4671, 4799, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_227 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4799, 4927, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_228 :
    b6r1_02bbaa_odBoxOk 5
      ⟨4927, 5055, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_229 :
    b6r1_02bbaa_odBoxOk 5
      ⟨5055, 5183, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_230 :
    b6r1_02bbaa_odBoxOk 5
      ⟨5183, 5311, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_231 :
    b6r1_02bbaa_odBoxOk 5
      ⟨5311, 5439, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_232 :
    b6r1_02bbaa_odBoxOk 5
      ⟨5439, 5567, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_233 :
    b6r1_02bbaa_odBoxOk 5
      ⟨5567, 5695, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_234 :
    b6r1_02bbaa_odBoxOk 5
      ⟨5695, 5823, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_235 :
    b6r1_02bbaa_odBoxOk 5
      ⟨5823, 5951, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_236 :
    b6r1_02bbaa_odBoxOk 5
      ⟨5951, 6079, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_237 :
    b6r1_02bbaa_odBoxOk 5
      ⟨6079, 6207, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_238 :
    b6r1_02bbaa_odBoxOk 5
      ⟨6207, 6335, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_239 :
    b6r1_02bbaa_odBoxOk 5
      ⟨6335, 6463, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_240 :
    b6r1_02bbaa_odBoxOk 5
      ⟨6463, 6591, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_241 :
    b6r1_02bbaa_odBoxOk 5
      ⟨6591, 6719, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_242 :
    b6r1_02bbaa_odBoxOk 5
      ⟨6719, 6847, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_243 :
    b6r1_02bbaa_odBoxOk 5
      ⟨6847, 7103, 256, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_244 :
    b6r1_02bbaa_odBoxOk 5
      ⟨7103, 7359, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_245 :
    b6r1_02bbaa_odBoxOk 5
      ⟨7359, 7615, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_246 :
    b6r1_02bbaa_odBoxOk 5
      ⟨7615, 7871, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_247 :
    b6r1_02bbaa_odBoxOk 5
      ⟨7871, 8127, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_248 :
    b6r1_02bbaa_odBoxOk 5
      ⟨8127, 8383, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_249 :
    b6r1_02bbaa_odBoxOk 5
      ⟨8383, 8639, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_250 :
    b6r1_02bbaa_odBoxOk 5
      ⟨8639, 8895, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_251 :
    b6r1_02bbaa_odBoxOk 5
      ⟨8895, 9151, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_252 :
    b6r1_02bbaa_odBoxOk 5
      ⟨9151, 9407, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_253 :
    b6r1_02bbaa_odBoxOk 5
      ⟨9407, 9663, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_254 :
    b6r1_02bbaa_odBoxOk 5
      ⟨9663, 9919, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_255 :
    b6r1_02bbaa_odBoxOk 5
      ⟨9919, 10175, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_256 :
    b6r1_02bbaa_odBoxOk 5
      ⟨10175, 10431, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_257 :
    b6r1_02bbaa_odBoxOk 5
      ⟨10431, 10687, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_258 :
    b6r1_02bbaa_odBoxOk 5
      ⟨10687, 10943, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_259 :
    b6r1_02bbaa_odBoxOk 5
      ⟨10943, 11199, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_260 :
    b6r1_02bbaa_odBoxOk 5
      ⟨11199, 11455, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_261 :
    b6r1_02bbaa_odBoxOk 5
      ⟨11455, 11711, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_262 :
    b6r1_02bbaa_odBoxOk 5
      ⟨11711, 12223, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_263 :
    b6r1_02bbaa_odBoxOk 5
      ⟨12223, 12288, 256, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 5
      48 1
      1727 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 5
      48 1
      6 1 (b6r1_02bbaa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_59 <|
  hr
private theorem b6r1_02bbaa_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 5
      48 1
      1835 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 5
      48 1
      1727 256 (b6r1_02bbaa_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_119 <|
  hr
private theorem b6r1_02bbaa_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 5
      48 1
      2399 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 5
      48 1
      1835 256 (b6r1_02bbaa_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_179 <|
  hr
private theorem b6r1_02bbaa_od5_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 5
      48 1
      6463 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 5
      48 1
      2399 256 (b6r1_02bbaa_od5_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_239 <|
  hr
private theorem b6r1_02bbaa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 5
      48 1
      6463 256 b6r1_02bbaa_od5_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od5_263 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02bbaa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 5
      48 1
      6 1 b6r1_02bbaa_od5_boxes = true :=
  b6r1_02bbaa_od5_ok_s0 <|
  b6r1_02bbaa_od5_ok_s1 <|
  b6r1_02bbaa_od5_ok_s2 <|
  b6r1_02bbaa_od5_ok_s3 <|
  b6r1_02bbaa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
