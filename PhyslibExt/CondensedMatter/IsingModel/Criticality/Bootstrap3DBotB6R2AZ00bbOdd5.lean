/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00bbCore

/-!
# Mixed Odd Chunk 5 for `[0.5176,0.5177]x[1.397875,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r2az_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2az_00bb_od5_0 :
    b6r2az_00bb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_1 :
    b6r2az_00bb_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_2 :
    b6r2az_00bb_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_3 :
    b6r2az_00bb_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_4 :
    b6r2az_00bb_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_5 :
    b6r2az_00bb_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_6 :
    b6r2az_00bb_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_7 :
    b6r2az_00bb_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_8 :
    b6r2az_00bb_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_9 :
    b6r2az_00bb_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_10 :
    b6r2az_00bb_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_11 :
    b6r2az_00bb_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_12 :
    b6r2az_00bb_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_13 :
    b6r2az_00bb_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_14 :
    b6r2az_00bb_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_15 :
    b6r2az_00bb_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_16 :
    b6r2az_00bb_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_17 :
    b6r2az_00bb_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_18 :
    b6r2az_00bb_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_19 :
    b6r2az_00bb_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_20 :
    b6r2az_00bb_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_21 :
    b6r2az_00bb_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_22 :
    b6r2az_00bb_odBoxOk 5
      ⟨837, 838, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_23 :
    b6r2az_00bb_odBoxOk 5
      ⟨838, 839, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_24 :
    b6r2az_00bb_odBoxOk 5
      ⟨839, 840, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_25 :
    b6r2az_00bb_odBoxOk 5
      ⟨840, 841, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_26 :
    b6r2az_00bb_odBoxOk 5
      ⟨841, 842, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_27 :
    b6r2az_00bb_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_28 :
    b6r2az_00bb_odBoxOk 5
      ⟨1685, 1686, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_29 :
    b6r2az_00bb_odBoxOk 5
      ⟨1686, 1687, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_30 :
    b6r2az_00bb_odBoxOk 5
      ⟨1687, 1688, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_31 :
    b6r2az_00bb_odBoxOk 5
      ⟨1688, 1689, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_32 :
    b6r2az_00bb_odBoxOk 5
      ⟨1689, 1690, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_33 :
    b6r2az_00bb_odBoxOk 5
      ⟨1690, 1691, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_34 :
    b6r2az_00bb_odBoxOk 5
      ⟨1691, 1692, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_35 :
    b6r2az_00bb_odBoxOk 5
      ⟨1692, 1693, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_36 :
    b6r2az_00bb_odBoxOk 5
      ⟨1693, 1694, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_37 :
    b6r2az_00bb_odBoxOk 5
      ⟨1694, 1695, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_38 :
    b6r2az_00bb_odBoxOk 5
      ⟨1695, 1696, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_39 :
    b6r2az_00bb_odBoxOk 5
      ⟨1696, 1697, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_40 :
    b6r2az_00bb_odBoxOk 5
      ⟨1697, 1698, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_41 :
    b6r2az_00bb_odBoxOk 5
      ⟨1698, 1699, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_42 :
    b6r2az_00bb_odBoxOk 5
      ⟨1699, 1700, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_43 :
    b6r2az_00bb_odBoxOk 5
      ⟨1700, 1701, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_44 :
    b6r2az_00bb_odBoxOk 5
      ⟨1701, 1703, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_45 :
    b6r2az_00bb_odBoxOk 5
      ⟨1703, 1705, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_46 :
    b6r2az_00bb_odBoxOk 5
      ⟨1705, 1707, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_47 :
    b6r2az_00bb_odBoxOk 5
      ⟨1707, 1709, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_48 :
    b6r2az_00bb_odBoxOk 5
      ⟨1709, 1711, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_49 :
    b6r2az_00bb_odBoxOk 5
      ⟨1711, 1713, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_50 :
    b6r2az_00bb_odBoxOk 5
      ⟨1713, 1715, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_51 :
    b6r2az_00bb_odBoxOk 5
      ⟨1715, 1717, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_52 :
    b6r2az_00bb_odBoxOk 5
      ⟨1717, 1719, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_53 :
    b6r2az_00bb_odBoxOk 5
      ⟨1719, 1721, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_54 :
    b6r2az_00bb_odBoxOk 5
      ⟨1721, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_55 :
    b6r2az_00bb_odBoxOk 5
      ⟨1723, 1725, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_56 :
    b6r2az_00bb_odBoxOk 5
      ⟨1725, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_57 :
    b6r2az_00bb_odBoxOk 5
      ⟨1727, 1729, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_58 :
    b6r2az_00bb_odBoxOk 5
      ⟨1729, 1731, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_59 :
    b6r2az_00bb_odBoxOk 5
      ⟨1731, 1733, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_60 :
    b6r2az_00bb_odBoxOk 5
      ⟨1733, 1735, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_61 :
    b6r2az_00bb_odBoxOk 5
      ⟨1735, 1737, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_62 :
    b6r2az_00bb_odBoxOk 5
      ⟨1737, 1739, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_63 :
    b6r2az_00bb_odBoxOk 5
      ⟨1739, 1741, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_64 :
    b6r2az_00bb_odBoxOk 5
      ⟨1741, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_65 :
    b6r2az_00bb_odBoxOk 5
      ⟨1743, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_66 :
    b6r2az_00bb_odBoxOk 5
      ⟨1745, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_67 :
    b6r2az_00bb_odBoxOk 5
      ⟨1747, 1749, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_68 :
    b6r2az_00bb_odBoxOk 5
      ⟨1749, 1751, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_69 :
    b6r2az_00bb_odBoxOk 5
      ⟨1751, 1753, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_70 :
    b6r2az_00bb_odBoxOk 5
      ⟨1753, 1755, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_71 :
    b6r2az_00bb_odBoxOk 5
      ⟨1755, 1757, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_72 :
    b6r2az_00bb_odBoxOk 5
      ⟨1757, 1759, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_73 :
    b6r2az_00bb_odBoxOk 5
      ⟨1759, 1761, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_74 :
    b6r2az_00bb_odBoxOk 5
      ⟨1761, 1763, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_75 :
    b6r2az_00bb_odBoxOk 5
      ⟨1763, 1765, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_76 :
    b6r2az_00bb_odBoxOk 5
      ⟨1765, 1767, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_77 :
    b6r2az_00bb_odBoxOk 5
      ⟨1767, 1769, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_78 :
    b6r2az_00bb_odBoxOk 5
      ⟨1769, 1771, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_79 :
    b6r2az_00bb_odBoxOk 5
      ⟨1771, 1773, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_80 :
    b6r2az_00bb_odBoxOk 5
      ⟨1773, 1775, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_81 :
    b6r2az_00bb_odBoxOk 5
      ⟨1775, 1777, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_82 :
    b6r2az_00bb_odBoxOk 5
      ⟨1777, 1779, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_83 :
    b6r2az_00bb_odBoxOk 5
      ⟨1779, 1781, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_84 :
    b6r2az_00bb_odBoxOk 5
      ⟨1781, 1783, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_85 :
    b6r2az_00bb_odBoxOk 5
      ⟨1783, 1785, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_86 :
    b6r2az_00bb_odBoxOk 5
      ⟨1785, 1787, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_87 :
    b6r2az_00bb_odBoxOk 5
      ⟨1787, 1789, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_88 :
    b6r2az_00bb_odBoxOk 5
      ⟨1789, 1791, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_89 :
    b6r2az_00bb_odBoxOk 5
      ⟨1791, 1793, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_90 :
    b6r2az_00bb_odBoxOk 5
      ⟨1793, 1795, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_91 :
    b6r2az_00bb_odBoxOk 5
      ⟨1795, 1797, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_92 :
    b6r2az_00bb_odBoxOk 5
      ⟨1797, 1799, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_93 :
    b6r2az_00bb_odBoxOk 5
      ⟨1799, 1801, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_94 :
    b6r2az_00bb_odBoxOk 5
      ⟨1801, 1803, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_95 :
    b6r2az_00bb_odBoxOk 5
      ⟨1803, 1805, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_96 :
    b6r2az_00bb_odBoxOk 5
      ⟨1805, 1807, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_97 :
    b6r2az_00bb_odBoxOk 5
      ⟨1807, 1809, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_98 :
    b6r2az_00bb_odBoxOk 5
      ⟨1809, 1811, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_99 :
    b6r2az_00bb_odBoxOk 5
      ⟨1811, 1813, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_100 :
    b6r2az_00bb_odBoxOk 5
      ⟨1813, 1815, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_101 :
    b6r2az_00bb_odBoxOk 5
      ⟨1815, 1817, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_102 :
    b6r2az_00bb_odBoxOk 5
      ⟨1817, 1819, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_103 :
    b6r2az_00bb_odBoxOk 5
      ⟨1819, 1821, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_104 :
    b6r2az_00bb_odBoxOk 5
      ⟨1821, 1823, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_105 :
    b6r2az_00bb_odBoxOk 5
      ⟨1823, 1825, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_106 :
    b6r2az_00bb_odBoxOk 5
      ⟨1825, 1827, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_107 :
    b6r2az_00bb_odBoxOk 5
      ⟨1827, 1829, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_108 :
    b6r2az_00bb_odBoxOk 5
      ⟨1829, 1833, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_109 :
    b6r2az_00bb_odBoxOk 5
      ⟨1833, 1837, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_110 :
    b6r2az_00bb_odBoxOk 5
      ⟨1837, 1841, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_111 :
    b6r2az_00bb_odBoxOk 5
      ⟨1841, 1845, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_112 :
    b6r2az_00bb_odBoxOk 5
      ⟨1845, 1849, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_113 :
    b6r2az_00bb_odBoxOk 5
      ⟨1849, 1853, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_114 :
    b6r2az_00bb_odBoxOk 5
      ⟨1853, 1857, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_115 :
    b6r2az_00bb_odBoxOk 5
      ⟨1857, 1861, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_116 :
    b6r2az_00bb_odBoxOk 5
      ⟨1861, 1865, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_117 :
    b6r2az_00bb_odBoxOk 5
      ⟨1865, 1869, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_118 :
    b6r2az_00bb_odBoxOk 5
      ⟨1869, 1873, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_119 :
    b6r2az_00bb_odBoxOk 5
      ⟨1873, 1877, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_120 :
    b6r2az_00bb_odBoxOk 5
      ⟨1877, 1881, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_121 :
    b6r2az_00bb_odBoxOk 5
      ⟨1881, 1889, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_122 :
    b6r2az_00bb_odBoxOk 5
      ⟨1889, 1897, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_123 :
    b6r2az_00bb_odBoxOk 5
      ⟨1897, 1905, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_124 :
    b6r2az_00bb_odBoxOk 5
      ⟨1905, 1913, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_125 :
    b6r2az_00bb_odBoxOk 5
      ⟨1913, 1921, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_126 :
    b6r2az_00bb_odBoxOk 5
      ⟨1921, 1929, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_127 :
    b6r2az_00bb_odBoxOk 5
      ⟨1929, 1937, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_128 :
    b6r2az_00bb_odBoxOk 5
      ⟨1937, 1945, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_129 :
    b6r2az_00bb_odBoxOk 5
      ⟨1945, 1953, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_130 :
    b6r2az_00bb_odBoxOk 5
      ⟨1953, 1961, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_131 :
    b6r2az_00bb_odBoxOk 5
      ⟨1961, 1969, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_132 :
    b6r2az_00bb_odBoxOk 5
      ⟨1969, 1977, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_133 :
    b6r2az_00bb_odBoxOk 5
      ⟨1977, 1985, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_134 :
    b6r2az_00bb_odBoxOk 5
      ⟨1985, 2001, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_135 :
    b6r2az_00bb_odBoxOk 5
      ⟨2001, 2017, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_136 :
    b6r2az_00bb_odBoxOk 5
      ⟨2017, 2033, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_137 :
    b6r2az_00bb_odBoxOk 5
      ⟨2033, 2049, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_138 :
    b6r2az_00bb_odBoxOk 5
      ⟨2049, 2065, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_139 :
    b6r2az_00bb_odBoxOk 5
      ⟨2065, 2081, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_140 :
    b6r2az_00bb_odBoxOk 5
      ⟨2081, 2097, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_141 :
    b6r2az_00bb_odBoxOk 5
      ⟨2097, 2113, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_142 :
    b6r2az_00bb_odBoxOk 5
      ⟨2113, 2129, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_143 :
    b6r2az_00bb_odBoxOk 5
      ⟨2129, 2145, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_144 :
    b6r2az_00bb_odBoxOk 5
      ⟨2145, 2161, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_145 :
    b6r2az_00bb_odBoxOk 5
      ⟨2161, 2177, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_146 :
    b6r2az_00bb_odBoxOk 5
      ⟨2177, 2193, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_147 :
    b6r2az_00bb_odBoxOk 5
      ⟨2193, 2209, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_148 :
    b6r2az_00bb_odBoxOk 5
      ⟨2209, 2241, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_149 :
    b6r2az_00bb_odBoxOk 5
      ⟨2241, 2273, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_150 :
    b6r2az_00bb_odBoxOk 5
      ⟨2273, 2305, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_151 :
    b6r2az_00bb_odBoxOk 5
      ⟨2305, 2337, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_152 :
    b6r2az_00bb_odBoxOk 5
      ⟨2337, 2369, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_153 :
    b6r2az_00bb_odBoxOk 5
      ⟨2369, 2401, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_154 :
    b6r2az_00bb_odBoxOk 5
      ⟨2401, 2433, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_155 :
    b6r2az_00bb_odBoxOk 5
      ⟨2433, 2465, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_156 :
    b6r2az_00bb_odBoxOk 5
      ⟨2465, 2497, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_157 :
    b6r2az_00bb_odBoxOk 5
      ⟨2497, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_158 :
    b6r2az_00bb_odBoxOk 5
      ⟨2529, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_159 :
    b6r2az_00bb_odBoxOk 5
      ⟨2561, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_160 :
    b6r2az_00bb_odBoxOk 5
      ⟨2593, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_161 :
    b6r2az_00bb_odBoxOk 5
      ⟨2625, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_162 :
    b6r2az_00bb_odBoxOk 5
      ⟨2657, 2689, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_163 :
    b6r2az_00bb_odBoxOk 5
      ⟨2689, 2721, 256, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_164 :
    b6r2az_00bb_odBoxOk 5
      ⟨2721, 2753, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_165 :
    b6r2az_00bb_odBoxOk 5
      ⟨2753, 2785, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_166 :
    b6r2az_00bb_odBoxOk 5
      ⟨2785, 2817, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_167 :
    b6r2az_00bb_odBoxOk 5
      ⟨2817, 2849, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_168 :
    b6r2az_00bb_odBoxOk 5
      ⟨2849, 2913, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_169 :
    b6r2az_00bb_odBoxOk 5
      ⟨2913, 2977, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_170 :
    b6r2az_00bb_odBoxOk 5
      ⟨2977, 3041, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_171 :
    b6r2az_00bb_odBoxOk 5
      ⟨3041, 3105, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_172 :
    b6r2az_00bb_odBoxOk 5
      ⟨3105, 3169, 256, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_173 :
    b6r2az_00bb_odBoxOk 5
      ⟨3169, 3233, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_174 :
    b6r2az_00bb_odBoxOk 5
      ⟨3233, 3297, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_175 :
    b6r2az_00bb_odBoxOk 5
      ⟨3297, 3361, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_176 :
    b6r2az_00bb_odBoxOk 5
      ⟨3361, 3425, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_177 :
    b6r2az_00bb_odBoxOk 5
      ⟨3425, 3489, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_178 :
    b6r2az_00bb_odBoxOk 5
      ⟨3489, 3553, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_179 :
    b6r2az_00bb_odBoxOk 5
      ⟨3553, 3617, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_180 :
    b6r2az_00bb_odBoxOk 5
      ⟨3617, 3681, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_181 :
    b6r2az_00bb_odBoxOk 5
      ⟨3681, 3745, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_182 :
    b6r2az_00bb_odBoxOk 5
      ⟨3745, 3809, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_183 :
    b6r2az_00bb_odBoxOk 5
      ⟨3809, 3873, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_184 :
    b6r2az_00bb_odBoxOk 5
      ⟨3873, 3937, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_185 :
    b6r2az_00bb_odBoxOk 5
      ⟨3937, 4001, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_186 :
    b6r2az_00bb_odBoxOk 5
      ⟨4001, 4065, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_187 :
    b6r2az_00bb_odBoxOk 5
      ⟨4065, 4129, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_188 :
    b6r2az_00bb_odBoxOk 5
      ⟨4129, 4257, 256, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_189 :
    b6r2az_00bb_odBoxOk 5
      ⟨4257, 4385, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_190 :
    b6r2az_00bb_odBoxOk 5
      ⟨4385, 4513, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_191 :
    b6r2az_00bb_odBoxOk 5
      ⟨4513, 4641, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_192 :
    b6r2az_00bb_odBoxOk 5
      ⟨4641, 4769, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_193 :
    b6r2az_00bb_odBoxOk 5
      ⟨4769, 4897, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_194 :
    b6r2az_00bb_odBoxOk 5
      ⟨4897, 5025, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_195 :
    b6r2az_00bb_odBoxOk 5
      ⟨5025, 5153, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_196 :
    b6r2az_00bb_odBoxOk 5
      ⟨5153, 5281, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_197 :
    b6r2az_00bb_odBoxOk 5
      ⟨5281, 5409, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_198 :
    b6r2az_00bb_odBoxOk 5
      ⟨5409, 5537, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_199 :
    b6r2az_00bb_odBoxOk 5
      ⟨5537, 5665, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_200 :
    b6r2az_00bb_odBoxOk 5
      ⟨5665, 5793, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_201 :
    b6r2az_00bb_odBoxOk 5
      ⟨5793, 5921, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_202 :
    b6r2az_00bb_odBoxOk 5
      ⟨5921, 6049, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_203 :
    b6r2az_00bb_odBoxOk 5
      ⟨6049, 6177, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_204 :
    b6r2az_00bb_odBoxOk 5
      ⟨6177, 6305, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_205 :
    b6r2az_00bb_odBoxOk 5
      ⟨6305, 6561, 256, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_206 :
    b6r2az_00bb_odBoxOk 5
      ⟨6561, 6817, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_207 :
    b6r2az_00bb_odBoxOk 5
      ⟨6817, 7073, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_208 :
    b6r2az_00bb_odBoxOk 5
      ⟨7073, 7329, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_209 :
    b6r2az_00bb_odBoxOk 5
      ⟨7329, 7585, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_210 :
    b6r2az_00bb_odBoxOk 5
      ⟨7585, 7841, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_211 :
    b6r2az_00bb_odBoxOk 5
      ⟨7841, 8097, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_212 :
    b6r2az_00bb_odBoxOk 5
      ⟨8097, 8353, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_213 :
    b6r2az_00bb_odBoxOk 5
      ⟨8353, 8609, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_214 :
    b6r2az_00bb_odBoxOk 5
      ⟨8609, 8865, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_215 :
    b6r2az_00bb_odBoxOk 5
      ⟨8865, 9121, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_216 :
    b6r2az_00bb_odBoxOk 5
      ⟨9121, 9377, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_217 :
    b6r2az_00bb_odBoxOk 5
      ⟨9377, 9633, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_218 :
    b6r2az_00bb_odBoxOk 5
      ⟨9633, 9889, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_219 :
    b6r2az_00bb_odBoxOk 5
      ⟨9889, 10145, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_220 :
    b6r2az_00bb_odBoxOk 5
      ⟨10145, 10401, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_221 :
    b6r2az_00bb_odBoxOk 5
      ⟨10401, 10657, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_222 :
    b6r2az_00bb_odBoxOk 5
      ⟨10657, 10913, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_223 :
    b6r2az_00bb_odBoxOk 5
      ⟨10913, 11425, 256, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_224 :
    b6r2az_00bb_odBoxOk 5
      ⟨22850, 23713, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_225 :
    b6r2az_00bb_odBoxOk 5
      ⟨23713, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 5
      48 1
      1733 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 5
      48 1
      6 1 (b6r2az_00bb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_59 <|
  hr
private theorem b6r2az_00bb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 5
      48 1
      1877 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 5
      48 1
      1733 256 (b6r2az_00bb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_119 <|
  hr
private theorem b6r2az_00bb_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 5
      48 1
      3617 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 5
      48 1
      1877 256 (b6r2az_00bb_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_179 <|
  hr
private theorem b6r2az_00bb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 5
      48 1
      3617 256 b6r2az_00bb_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od5_225 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2az_00bb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 5
      48 1
      6 1 b6r2az_00bb_od5_boxes = true :=
  b6r2az_00bb_od5_ok_s0 <|
  b6r2az_00bb_od5_ok_s1 <|
  b6r2az_00bb_od5_ok_s2 <|
  b6r2az_00bb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
