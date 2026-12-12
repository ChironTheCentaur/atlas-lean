/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q02baCore

/-!
# Mixed Odd Chunk 5 for `[0.5165,0.51675]x[1.3975,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t07q_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_02ba_od5_0 :
    m9t07q_02ba_odBoxOk 5
      ⟨96, 97, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_1 :
    m9t07q_02ba_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_2 :
    m9t07q_02ba_odBoxOk 5
      ⟨98, 99, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_3 :
    m9t07q_02ba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_4 :
    m9t07q_02ba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_5 :
    m9t07q_02ba_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_6 :
    m9t07q_02ba_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_7 :
    m9t07q_02ba_odBoxOk 5
      ⟨202, 203, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_8 :
    m9t07q_02ba_odBoxOk 5
      ⟨203, 204, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_9 :
    m9t07q_02ba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_10 :
    m9t07q_02ba_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_11 :
    m9t07q_02ba_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_12 :
    m9t07q_02ba_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_13 :
    m9t07q_02ba_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_14 :
    m9t07q_02ba_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_15 :
    m9t07q_02ba_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_16 :
    m9t07q_02ba_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_17 :
    m9t07q_02ba_odBoxOk 5
      ⟨832, 833, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_18 :
    m9t07q_02ba_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_19 :
    m9t07q_02ba_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_20 :
    m9t07q_02ba_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_21 :
    m9t07q_02ba_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_22 :
    m9t07q_02ba_odBoxOk 5
      ⟨837, 838, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_23 :
    m9t07q_02ba_odBoxOk 5
      ⟨838, 839, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_24 :
    m9t07q_02ba_odBoxOk 5
      ⟨839, 840, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_25 :
    m9t07q_02ba_odBoxOk 5
      ⟨840, 841, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_26 :
    m9t07q_02ba_odBoxOk 5
      ⟨841, 842, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_27 :
    m9t07q_02ba_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_28 :
    m9t07q_02ba_odBoxOk 5
      ⟨1685, 1686, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_29 :
    m9t07q_02ba_odBoxOk 5
      ⟨1686, 1687, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_30 :
    m9t07q_02ba_odBoxOk 5
      ⟨1687, 1688, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_31 :
    m9t07q_02ba_odBoxOk 5
      ⟨1688, 1689, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_32 :
    m9t07q_02ba_odBoxOk 5
      ⟨1689, 1690, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_33 :
    m9t07q_02ba_odBoxOk 5
      ⟨1690, 1691, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_34 :
    m9t07q_02ba_odBoxOk 5
      ⟨1691, 1692, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_35 :
    m9t07q_02ba_odBoxOk 5
      ⟨1692, 1693, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_36 :
    m9t07q_02ba_odBoxOk 5
      ⟨1693, 1694, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_37 :
    m9t07q_02ba_odBoxOk 5
      ⟨1694, 1695, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_38 :
    m9t07q_02ba_odBoxOk 5
      ⟨1695, 1696, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_39 :
    m9t07q_02ba_odBoxOk 5
      ⟨1696, 1697, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_40 :
    m9t07q_02ba_odBoxOk 5
      ⟨1697, 1698, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_41 :
    m9t07q_02ba_odBoxOk 5
      ⟨1698, 1699, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_42 :
    m9t07q_02ba_odBoxOk 5
      ⟨1699, 1701, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_43 :
    m9t07q_02ba_odBoxOk 5
      ⟨1701, 1703, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_44 :
    m9t07q_02ba_odBoxOk 5
      ⟨1703, 1705, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_45 :
    m9t07q_02ba_odBoxOk 5
      ⟨1705, 1707, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_46 :
    m9t07q_02ba_odBoxOk 5
      ⟨1707, 1709, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_47 :
    m9t07q_02ba_odBoxOk 5
      ⟨1709, 1711, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_48 :
    m9t07q_02ba_odBoxOk 5
      ⟨1711, 1713, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_49 :
    m9t07q_02ba_odBoxOk 5
      ⟨1713, 1715, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_50 :
    m9t07q_02ba_odBoxOk 5
      ⟨1715, 1717, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_51 :
    m9t07q_02ba_odBoxOk 5
      ⟨1717, 1719, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_52 :
    m9t07q_02ba_odBoxOk 5
      ⟨1719, 1721, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_53 :
    m9t07q_02ba_odBoxOk 5
      ⟨1721, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_54 :
    m9t07q_02ba_odBoxOk 5
      ⟨1723, 1725, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_55 :
    m9t07q_02ba_odBoxOk 5
      ⟨1725, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_56 :
    m9t07q_02ba_odBoxOk 5
      ⟨1727, 1729, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_57 :
    m9t07q_02ba_odBoxOk 5
      ⟨1729, 1731, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_58 :
    m9t07q_02ba_odBoxOk 5
      ⟨1731, 1733, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_59 :
    m9t07q_02ba_odBoxOk 5
      ⟨1733, 1735, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_60 :
    m9t07q_02ba_odBoxOk 5
      ⟨1735, 1737, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_61 :
    m9t07q_02ba_odBoxOk 5
      ⟨1737, 1739, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_62 :
    m9t07q_02ba_odBoxOk 5
      ⟨1739, 1741, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_63 :
    m9t07q_02ba_odBoxOk 5
      ⟨1741, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_64 :
    m9t07q_02ba_odBoxOk 5
      ⟨1743, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_65 :
    m9t07q_02ba_odBoxOk 5
      ⟨1745, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_66 :
    m9t07q_02ba_odBoxOk 5
      ⟨1747, 1749, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_67 :
    m9t07q_02ba_odBoxOk 5
      ⟨1749, 1751, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_68 :
    m9t07q_02ba_odBoxOk 5
      ⟨1751, 1753, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_69 :
    m9t07q_02ba_odBoxOk 5
      ⟨1753, 1755, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_70 :
    m9t07q_02ba_odBoxOk 5
      ⟨1755, 1757, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_71 :
    m9t07q_02ba_odBoxOk 5
      ⟨1757, 1759, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_72 :
    m9t07q_02ba_odBoxOk 5
      ⟨1759, 1761, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_73 :
    m9t07q_02ba_odBoxOk 5
      ⟨1761, 1763, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_74 :
    m9t07q_02ba_odBoxOk 5
      ⟨1763, 1765, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_75 :
    m9t07q_02ba_odBoxOk 5
      ⟨1765, 1767, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_76 :
    m9t07q_02ba_odBoxOk 5
      ⟨1767, 1769, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_77 :
    m9t07q_02ba_odBoxOk 5
      ⟨1769, 1771, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_78 :
    m9t07q_02ba_odBoxOk 5
      ⟨1771, 1773, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_79 :
    m9t07q_02ba_odBoxOk 5
      ⟨1773, 1775, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_80 :
    m9t07q_02ba_odBoxOk 5
      ⟨1775, 1777, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_81 :
    m9t07q_02ba_odBoxOk 5
      ⟨1777, 1779, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_82 :
    m9t07q_02ba_odBoxOk 5
      ⟨1779, 1781, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_83 :
    m9t07q_02ba_odBoxOk 5
      ⟨1781, 1783, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_84 :
    m9t07q_02ba_odBoxOk 5
      ⟨1783, 1785, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_85 :
    m9t07q_02ba_odBoxOk 5
      ⟨1785, 1787, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_86 :
    m9t07q_02ba_odBoxOk 5
      ⟨1787, 1789, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_87 :
    m9t07q_02ba_odBoxOk 5
      ⟨1789, 1791, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_88 :
    m9t07q_02ba_odBoxOk 5
      ⟨1791, 1793, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_89 :
    m9t07q_02ba_odBoxOk 5
      ⟨1793, 1795, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_90 :
    m9t07q_02ba_odBoxOk 5
      ⟨1795, 1797, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_91 :
    m9t07q_02ba_odBoxOk 5
      ⟨1797, 1799, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_92 :
    m9t07q_02ba_odBoxOk 5
      ⟨1799, 1801, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_93 :
    m9t07q_02ba_odBoxOk 5
      ⟨1801, 1803, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_94 :
    m9t07q_02ba_odBoxOk 5
      ⟨1803, 1805, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_95 :
    m9t07q_02ba_odBoxOk 5
      ⟨1805, 1807, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_96 :
    m9t07q_02ba_odBoxOk 5
      ⟨1807, 1809, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_97 :
    m9t07q_02ba_odBoxOk 5
      ⟨1809, 1811, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_98 :
    m9t07q_02ba_odBoxOk 5
      ⟨1811, 1813, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_99 :
    m9t07q_02ba_odBoxOk 5
      ⟨1813, 1815, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_100 :
    m9t07q_02ba_odBoxOk 5
      ⟨1815, 1817, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_101 :
    m9t07q_02ba_odBoxOk 5
      ⟨1817, 1819, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_102 :
    m9t07q_02ba_odBoxOk 5
      ⟨1819, 1821, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_103 :
    m9t07q_02ba_odBoxOk 5
      ⟨1821, 1823, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_104 :
    m9t07q_02ba_odBoxOk 5
      ⟨1823, 1825, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_105 :
    m9t07q_02ba_odBoxOk 5
      ⟨1825, 1827, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_106 :
    m9t07q_02ba_odBoxOk 5
      ⟨1827, 1829, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_107 :
    m9t07q_02ba_odBoxOk 5
      ⟨1829, 1831, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_108 :
    m9t07q_02ba_odBoxOk 5
      ⟨1831, 1833, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_109 :
    m9t07q_02ba_odBoxOk 5
      ⟨1833, 1835, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_110 :
    m9t07q_02ba_odBoxOk 5
      ⟨1835, 1837, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_111 :
    m9t07q_02ba_odBoxOk 5
      ⟨1837, 1841, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_112 :
    m9t07q_02ba_odBoxOk 5
      ⟨1841, 1845, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_113 :
    m9t07q_02ba_odBoxOk 5
      ⟨1845, 1849, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_114 :
    m9t07q_02ba_odBoxOk 5
      ⟨1849, 1853, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_115 :
    m9t07q_02ba_odBoxOk 5
      ⟨1853, 1857, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_116 :
    m9t07q_02ba_odBoxOk 5
      ⟨1857, 1861, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_117 :
    m9t07q_02ba_odBoxOk 5
      ⟨1861, 1865, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_118 :
    m9t07q_02ba_odBoxOk 5
      ⟨1865, 1869, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_119 :
    m9t07q_02ba_odBoxOk 5
      ⟨1869, 1873, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_120 :
    m9t07q_02ba_odBoxOk 5
      ⟨1873, 1877, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_121 :
    m9t07q_02ba_odBoxOk 5
      ⟨1877, 1881, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_122 :
    m9t07q_02ba_odBoxOk 5
      ⟨1881, 1885, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_123 :
    m9t07q_02ba_odBoxOk 5
      ⟨1885, 1889, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_124 :
    m9t07q_02ba_odBoxOk 5
      ⟨1889, 1897, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_125 :
    m9t07q_02ba_odBoxOk 5
      ⟨1897, 1905, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_126 :
    m9t07q_02ba_odBoxOk 5
      ⟨1905, 1913, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_127 :
    m9t07q_02ba_odBoxOk 5
      ⟨1913, 1921, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_128 :
    m9t07q_02ba_odBoxOk 5
      ⟨1921, 1929, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_129 :
    m9t07q_02ba_odBoxOk 5
      ⟨1929, 1937, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_130 :
    m9t07q_02ba_odBoxOk 5
      ⟨1937, 1945, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_131 :
    m9t07q_02ba_odBoxOk 5
      ⟨1945, 1953, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_132 :
    m9t07q_02ba_odBoxOk 5
      ⟨1953, 1961, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_133 :
    m9t07q_02ba_odBoxOk 5
      ⟨1961, 1969, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_134 :
    m9t07q_02ba_odBoxOk 5
      ⟨1969, 1977, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_135 :
    m9t07q_02ba_odBoxOk 5
      ⟨1977, 1985, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_136 :
    m9t07q_02ba_odBoxOk 5
      ⟨1985, 1993, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_137 :
    m9t07q_02ba_odBoxOk 5
      ⟨1993, 2009, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_138 :
    m9t07q_02ba_odBoxOk 5
      ⟨2009, 2025, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_139 :
    m9t07q_02ba_odBoxOk 5
      ⟨2025, 2041, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_140 :
    m9t07q_02ba_odBoxOk 5
      ⟨2041, 2057, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_141 :
    m9t07q_02ba_odBoxOk 5
      ⟨2057, 2073, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_142 :
    m9t07q_02ba_odBoxOk 5
      ⟨2073, 2089, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_143 :
    m9t07q_02ba_odBoxOk 5
      ⟨2089, 2105, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_144 :
    m9t07q_02ba_odBoxOk 5
      ⟨2105, 2121, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_145 :
    m9t07q_02ba_odBoxOk 5
      ⟨2121, 2137, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_146 :
    m9t07q_02ba_odBoxOk 5
      ⟨2137, 2153, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_147 :
    m9t07q_02ba_odBoxOk 5
      ⟨2153, 2169, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_148 :
    m9t07q_02ba_odBoxOk 5
      ⟨2169, 2185, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_149 :
    m9t07q_02ba_odBoxOk 5
      ⟨2185, 2201, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_150 :
    m9t07q_02ba_odBoxOk 5
      ⟨2201, 2233, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_151 :
    m9t07q_02ba_odBoxOk 5
      ⟨2233, 2265, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_152 :
    m9t07q_02ba_odBoxOk 5
      ⟨2265, 2297, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_153 :
    m9t07q_02ba_odBoxOk 5
      ⟨2297, 2329, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_154 :
    m9t07q_02ba_odBoxOk 5
      ⟨2329, 2361, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_155 :
    m9t07q_02ba_odBoxOk 5
      ⟨2361, 2393, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_156 :
    m9t07q_02ba_odBoxOk 5
      ⟨2393, 2425, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_157 :
    m9t07q_02ba_odBoxOk 5
      ⟨2425, 2457, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_158 :
    m9t07q_02ba_odBoxOk 5
      ⟨2457, 2489, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_159 :
    m9t07q_02ba_odBoxOk 5
      ⟨2489, 2521, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_160 :
    m9t07q_02ba_odBoxOk 5
      ⟨2521, 2553, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_161 :
    m9t07q_02ba_odBoxOk 5
      ⟨2553, 2585, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_162 :
    m9t07q_02ba_odBoxOk 5
      ⟨2585, 2617, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_163 :
    m9t07q_02ba_odBoxOk 5
      ⟨2617, 2649, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_164 :
    m9t07q_02ba_odBoxOk 5
      ⟨2649, 2681, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_165 :
    m9t07q_02ba_odBoxOk 5
      ⟨2681, 2745, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_166 :
    m9t07q_02ba_odBoxOk 5
      ⟨2745, 2809, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_167 :
    m9t07q_02ba_odBoxOk 5
      ⟨2809, 2873, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_168 :
    m9t07q_02ba_odBoxOk 5
      ⟨2873, 2937, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_169 :
    m9t07q_02ba_odBoxOk 5
      ⟨2937, 3001, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_170 :
    m9t07q_02ba_odBoxOk 5
      ⟨3001, 3065, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_171 :
    m9t07q_02ba_odBoxOk 5
      ⟨3065, 3129, 256, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_172 :
    m9t07q_02ba_odBoxOk 5
      ⟨3129, 3193, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_173 :
    m9t07q_02ba_odBoxOk 5
      ⟨3193, 3257, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_174 :
    m9t07q_02ba_odBoxOk 5
      ⟨3257, 3321, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_175 :
    m9t07q_02ba_odBoxOk 5
      ⟨3321, 3385, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_176 :
    m9t07q_02ba_odBoxOk 5
      ⟨3385, 3449, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_177 :
    m9t07q_02ba_odBoxOk 5
      ⟨3449, 3513, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_178 :
    m9t07q_02ba_odBoxOk 5
      ⟨3513, 3577, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_179 :
    m9t07q_02ba_odBoxOk 5
      ⟨3577, 3641, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_180 :
    m9t07q_02ba_odBoxOk 5
      ⟨3641, 3769, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_181 :
    m9t07q_02ba_odBoxOk 5
      ⟨3769, 3897, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_182 :
    m9t07q_02ba_odBoxOk 5
      ⟨3897, 4025, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_183 :
    m9t07q_02ba_odBoxOk 5
      ⟨4025, 4153, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_184 :
    m9t07q_02ba_odBoxOk 5
      ⟨4153, 4281, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_185 :
    m9t07q_02ba_odBoxOk 5
      ⟨4281, 4409, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_186 :
    m9t07q_02ba_odBoxOk 5
      ⟨4409, 4537, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_187 :
    m9t07q_02ba_odBoxOk 5
      ⟨4537, 4665, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_188 :
    m9t07q_02ba_odBoxOk 5
      ⟨4665, 4793, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_189 :
    m9t07q_02ba_odBoxOk 5
      ⟨4793, 4921, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_190 :
    m9t07q_02ba_odBoxOk 5
      ⟨4921, 5049, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_191 :
    m9t07q_02ba_odBoxOk 5
      ⟨5049, 5177, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_192 :
    m9t07q_02ba_odBoxOk 5
      ⟨5177, 5305, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_193 :
    m9t07q_02ba_odBoxOk 5
      ⟨5305, 5433, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_194 :
    m9t07q_02ba_odBoxOk 5
      ⟨5433, 5561, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_195 :
    m9t07q_02ba_odBoxOk 5
      ⟨5561, 5817, 256, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_196 :
    m9t07q_02ba_odBoxOk 5
      ⟨5817, 6073, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_197 :
    m9t07q_02ba_odBoxOk 5
      ⟨6073, 6329, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_198 :
    m9t07q_02ba_odBoxOk 5
      ⟨6329, 6585, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_199 :
    m9t07q_02ba_odBoxOk 5
      ⟨6585, 6841, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_200 :
    m9t07q_02ba_odBoxOk 5
      ⟨6841, 7097, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_201 :
    m9t07q_02ba_odBoxOk 5
      ⟨7097, 7353, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_202 :
    m9t07q_02ba_odBoxOk 5
      ⟨7353, 7609, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_203 :
    m9t07q_02ba_odBoxOk 5
      ⟨7609, 7865, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_204 :
    m9t07q_02ba_odBoxOk 5
      ⟨7865, 8121, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_205 :
    m9t07q_02ba_odBoxOk 5
      ⟨8121, 8377, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_206 :
    m9t07q_02ba_odBoxOk 5
      ⟨8377, 8633, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_207 :
    m9t07q_02ba_odBoxOk 5
      ⟨8633, 8889, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_208 :
    m9t07q_02ba_odBoxOk 5
      ⟨8889, 9145, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_209 :
    m9t07q_02ba_odBoxOk 5
      ⟨9145, 9401, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_210 :
    m9t07q_02ba_odBoxOk 5
      ⟨9401, 9913, 256, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_211 :
    m9t07q_02ba_odBoxOk 5
      ⟨9913, 10425, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_212 :
    m9t07q_02ba_odBoxOk 5
      ⟨10425, 10937, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_213 :
    m9t07q_02ba_odBoxOk 5
      ⟨10937, 11449, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_214 :
    m9t07q_02ba_odBoxOk 5
      ⟨22898, 23737, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_215 :
    m9t07q_02ba_odBoxOk 5
      ⟨23737, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 5
      48 1
      1735 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 5
      48 1
      6 1 (m9t07q_02ba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_59 <|
  hr
private theorem m9t07q_02ba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 5
      48 1
      1873 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 5
      48 1
      1735 256 (m9t07q_02ba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_119 <|
  hr
private theorem m9t07q_02ba_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 5
      48 1
      3641 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 5
      48 1
      1873 256 (m9t07q_02ba_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_179 <|
  hr
private theorem m9t07q_02ba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 5
      48 1
      3641 256 m9t07q_02ba_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od5_215 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_02ba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 5
      48 1
      6 1 m9t07q_02ba_od5_boxes = true :=
  m9t07q_02ba_od5_ok_s0 <|
  m9t07q_02ba_od5_ok_s1 <|
  m9t07q_02ba_od5_ok_s2 <|
  m9t07q_02ba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
