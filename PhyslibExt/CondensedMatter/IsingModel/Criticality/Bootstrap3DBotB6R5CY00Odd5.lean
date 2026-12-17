/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5CY00Core

/-!
# Mixed Odd Chunk 5 for `[0.51735,0.5177]x[1.3991,1.3992]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r5cy_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5cy_00_od5_0 :
    b6r5cy_00_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_1 :
    b6r5cy_00_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_2 :
    b6r5cy_00_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_3 :
    b6r5cy_00_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_4 :
    b6r5cy_00_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_5 :
    b6r5cy_00_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_6 :
    b6r5cy_00_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_7 :
    b6r5cy_00_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_8 :
    b6r5cy_00_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_9 :
    b6r5cy_00_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_10 :
    b6r5cy_00_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_11 :
    b6r5cy_00_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_12 :
    b6r5cy_00_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_13 :
    b6r5cy_00_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_14 :
    b6r5cy_00_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_15 :
    b6r5cy_00_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_16 :
    b6r5cy_00_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_17 :
    b6r5cy_00_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_18 :
    b6r5cy_00_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_19 :
    b6r5cy_00_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_20 :
    b6r5cy_00_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_21 :
    b6r5cy_00_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_22 :
    b6r5cy_00_odBoxOk 5
      ⟨837, 838, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_23 :
    b6r5cy_00_odBoxOk 5
      ⟨838, 839, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_24 :
    b6r5cy_00_odBoxOk 5
      ⟨1678, 1679, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_25 :
    b6r5cy_00_odBoxOk 5
      ⟨1679, 1680, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_26 :
    b6r5cy_00_odBoxOk 5
      ⟨1680, 1681, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_27 :
    b6r5cy_00_odBoxOk 5
      ⟨1681, 1682, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_28 :
    b6r5cy_00_odBoxOk 5
      ⟨1682, 1683, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_29 :
    b6r5cy_00_odBoxOk 5
      ⟨1683, 1684, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_30 :
    b6r5cy_00_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_31 :
    b6r5cy_00_odBoxOk 5
      ⟨1685, 1686, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_32 :
    b6r5cy_00_odBoxOk 5
      ⟨1686, 1687, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_33 :
    b6r5cy_00_odBoxOk 5
      ⟨1687, 1688, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_34 :
    b6r5cy_00_odBoxOk 5
      ⟨1688, 1689, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_35 :
    b6r5cy_00_odBoxOk 5
      ⟨1689, 1690, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_36 :
    b6r5cy_00_odBoxOk 5
      ⟨1690, 1691, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_37 :
    b6r5cy_00_odBoxOk 5
      ⟨1691, 1692, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_38 :
    b6r5cy_00_odBoxOk 5
      ⟨1692, 1693, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_39 :
    b6r5cy_00_odBoxOk 5
      ⟨1693, 1694, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_40 :
    b6r5cy_00_odBoxOk 5
      ⟨1694, 1695, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_41 :
    b6r5cy_00_odBoxOk 5
      ⟨1695, 1696, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_42 :
    b6r5cy_00_odBoxOk 5
      ⟨1696, 1697, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_43 :
    b6r5cy_00_odBoxOk 5
      ⟨1697, 1698, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_44 :
    b6r5cy_00_odBoxOk 5
      ⟨1698, 1699, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_45 :
    b6r5cy_00_odBoxOk 5
      ⟨1699, 1700, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_46 :
    b6r5cy_00_odBoxOk 5
      ⟨1700, 1701, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_47 :
    b6r5cy_00_odBoxOk 5
      ⟨1701, 1702, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_48 :
    b6r5cy_00_odBoxOk 5
      ⟨1702, 1703, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_49 :
    b6r5cy_00_odBoxOk 5
      ⟨1703, 1704, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_50 :
    b6r5cy_00_odBoxOk 5
      ⟨1704, 1705, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_51 :
    b6r5cy_00_odBoxOk 5
      ⟨1705, 1706, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_52 :
    b6r5cy_00_odBoxOk 5
      ⟨1706, 1707, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_53 :
    b6r5cy_00_odBoxOk 5
      ⟨1707, 1708, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_54 :
    b6r5cy_00_odBoxOk 5
      ⟨1708, 1709, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_55 :
    b6r5cy_00_odBoxOk 5
      ⟨1709, 1710, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_56 :
    b6r5cy_00_odBoxOk 5
      ⟨1710, 1711, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_57 :
    b6r5cy_00_odBoxOk 5
      ⟨1711, 1712, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_58 :
    b6r5cy_00_odBoxOk 5
      ⟨1712, 1713, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_59 :
    b6r5cy_00_odBoxOk 5
      ⟨1713, 1715, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_60 :
    b6r5cy_00_odBoxOk 5
      ⟨1715, 1717, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_61 :
    b6r5cy_00_odBoxOk 5
      ⟨1717, 1719, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_62 :
    b6r5cy_00_odBoxOk 5
      ⟨1719, 1721, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_63 :
    b6r5cy_00_odBoxOk 5
      ⟨1721, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_64 :
    b6r5cy_00_odBoxOk 5
      ⟨1723, 1725, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_65 :
    b6r5cy_00_odBoxOk 5
      ⟨1725, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_66 :
    b6r5cy_00_odBoxOk 5
      ⟨1727, 1729, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_67 :
    b6r5cy_00_odBoxOk 5
      ⟨1729, 1731, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_68 :
    b6r5cy_00_odBoxOk 5
      ⟨1731, 1733, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_69 :
    b6r5cy_00_odBoxOk 5
      ⟨1733, 1735, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_70 :
    b6r5cy_00_odBoxOk 5
      ⟨1735, 1737, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_71 :
    b6r5cy_00_odBoxOk 5
      ⟨1737, 1739, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_72 :
    b6r5cy_00_odBoxOk 5
      ⟨1739, 1741, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_73 :
    b6r5cy_00_odBoxOk 5
      ⟨1741, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_74 :
    b6r5cy_00_odBoxOk 5
      ⟨1743, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_75 :
    b6r5cy_00_odBoxOk 5
      ⟨1745, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_76 :
    b6r5cy_00_odBoxOk 5
      ⟨1747, 1749, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_77 :
    b6r5cy_00_odBoxOk 5
      ⟨1749, 1751, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_78 :
    b6r5cy_00_odBoxOk 5
      ⟨1751, 1753, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_79 :
    b6r5cy_00_odBoxOk 5
      ⟨1753, 1755, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_80 :
    b6r5cy_00_odBoxOk 5
      ⟨1755, 1757, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_81 :
    b6r5cy_00_odBoxOk 5
      ⟨1757, 1759, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_82 :
    b6r5cy_00_odBoxOk 5
      ⟨1759, 1761, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_83 :
    b6r5cy_00_odBoxOk 5
      ⟨1761, 1763, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_84 :
    b6r5cy_00_odBoxOk 5
      ⟨1763, 1765, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_85 :
    b6r5cy_00_odBoxOk 5
      ⟨1765, 1767, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_86 :
    b6r5cy_00_odBoxOk 5
      ⟨1767, 1769, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_87 :
    b6r5cy_00_odBoxOk 5
      ⟨1769, 1771, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_88 :
    b6r5cy_00_odBoxOk 5
      ⟨1771, 1773, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_89 :
    b6r5cy_00_odBoxOk 5
      ⟨1773, 1775, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_90 :
    b6r5cy_00_odBoxOk 5
      ⟨1775, 1777, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_91 :
    b6r5cy_00_odBoxOk 5
      ⟨1777, 1779, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_92 :
    b6r5cy_00_odBoxOk 5
      ⟨1779, 1781, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_93 :
    b6r5cy_00_odBoxOk 5
      ⟨1781, 1783, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_94 :
    b6r5cy_00_odBoxOk 5
      ⟨1783, 1785, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_95 :
    b6r5cy_00_odBoxOk 5
      ⟨1785, 1786, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_96 :
    b6r5cy_00_odBoxOk 5
      ⟨1786, 1787, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_97 :
    b6r5cy_00_odBoxOk 5
      ⟨1787, 1788, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_98 :
    b6r5cy_00_odBoxOk 5
      ⟨1788, 1789, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_99 :
    b6r5cy_00_odBoxOk 5
      ⟨1789, 1790, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_100 :
    b6r5cy_00_odBoxOk 5
      ⟨1790, 1791, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_101 :
    b6r5cy_00_odBoxOk 5
      ⟨1791, 1792, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_102 :
    b6r5cy_00_odBoxOk 5
      ⟨1792, 1793, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_103 :
    b6r5cy_00_odBoxOk 5
      ⟨1793, 1794, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_104 :
    b6r5cy_00_odBoxOk 5
      ⟨1794, 1795, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_105 :
    b6r5cy_00_odBoxOk 5
      ⟨1795, 1796, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_106 :
    b6r5cy_00_odBoxOk 5
      ⟨1796, 1797, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_107 :
    b6r5cy_00_odBoxOk 5
      ⟨1797, 1798, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_108 :
    b6r5cy_00_odBoxOk 5
      ⟨1798, 1799, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_109 :
    b6r5cy_00_odBoxOk 5
      ⟨1799, 1800, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_110 :
    b6r5cy_00_odBoxOk 5
      ⟨1800, 1801, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_111 :
    b6r5cy_00_odBoxOk 5
      ⟨1801, 1802, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_112 :
    b6r5cy_00_odBoxOk 5
      ⟨1802, 1803, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_113 :
    b6r5cy_00_odBoxOk 5
      ⟨1803, 1804, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_114 :
    b6r5cy_00_odBoxOk 5
      ⟨1804, 1805, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_115 :
    b6r5cy_00_odBoxOk 5
      ⟨1805, 1806, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_116 :
    b6r5cy_00_odBoxOk 5
      ⟨1806, 1807, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_117 :
    b6r5cy_00_odBoxOk 5
      ⟨1807, 1808, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_118 :
    b6r5cy_00_odBoxOk 5
      ⟨1808, 1809, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_119 :
    b6r5cy_00_odBoxOk 5
      ⟨1809, 1810, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_120 :
    b6r5cy_00_odBoxOk 5
      ⟨1810, 1811, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_121 :
    b6r5cy_00_odBoxOk 5
      ⟨1811, 1812, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_122 :
    b6r5cy_00_odBoxOk 5
      ⟨1812, 1813, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_123 :
    b6r5cy_00_odBoxOk 5
      ⟨1813, 1814, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_124 :
    b6r5cy_00_odBoxOk 5
      ⟨907, 908, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_125 :
    b6r5cy_00_odBoxOk 5
      ⟨908, 909, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_126 :
    b6r5cy_00_odBoxOk 5
      ⟨909, 910, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_127 :
    b6r5cy_00_odBoxOk 5
      ⟨910, 911, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_128 :
    b6r5cy_00_odBoxOk 5
      ⟨911, 912, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_129 :
    b6r5cy_00_odBoxOk 5
      ⟨912, 913, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_130 :
    b6r5cy_00_odBoxOk 5
      ⟨913, 914, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_131 :
    b6r5cy_00_odBoxOk 5
      ⟨914, 915, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_132 :
    b6r5cy_00_odBoxOk 5
      ⟨915, 916, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_133 :
    b6r5cy_00_odBoxOk 5
      ⟨916, 917, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_134 :
    b6r5cy_00_odBoxOk 5
      ⟨917, 918, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_135 :
    b6r5cy_00_odBoxOk 5
      ⟨918, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_136 :
    b6r5cy_00_odBoxOk 5
      ⟨919, 920, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_137 :
    b6r5cy_00_odBoxOk 5
      ⟨460, 461, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_138 :
    b6r5cy_00_odBoxOk 5
      ⟨461, 462, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_139 :
    b6r5cy_00_odBoxOk 5
      ⟨462, 463, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_140 :
    b6r5cy_00_odBoxOk 5
      ⟨463, 464, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_141 :
    b6r5cy_00_odBoxOk 5
      ⟨464, 465, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_142 :
    b6r5cy_00_odBoxOk 5
      ⟨465, 466, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_143 :
    b6r5cy_00_odBoxOk 5
      ⟨466, 467, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_144 :
    b6r5cy_00_odBoxOk 5
      ⟨467, 468, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_145 :
    b6r5cy_00_odBoxOk 5
      ⟨468, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_146 :
    b6r5cy_00_odBoxOk 5
      ⟨469, 470, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_147 :
    b6r5cy_00_odBoxOk 5
      ⟨470, 471, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_148 :
    b6r5cy_00_odBoxOk 5
      ⟨471, 472, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_149 :
    b6r5cy_00_odBoxOk 5
      ⟨472, 473, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_150 :
    b6r5cy_00_odBoxOk 5
      ⟨473, 475, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_151 :
    b6r5cy_00_odBoxOk 5
      ⟨475, 477, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_152 :
    b6r5cy_00_odBoxOk 5
      ⟨477, 479, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_153 :
    b6r5cy_00_odBoxOk 5
      ⟨479, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_154 :
    b6r5cy_00_odBoxOk 5
      ⟨481, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_155 :
    b6r5cy_00_odBoxOk 5
      ⟨483, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_156 :
    b6r5cy_00_odBoxOk 5
      ⟨485, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_157 :
    b6r5cy_00_odBoxOk 5
      ⟨487, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_158 :
    b6r5cy_00_odBoxOk 5
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_159 :
    b6r5cy_00_odBoxOk 5
      ⟨491, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_160 :
    b6r5cy_00_odBoxOk 5
      ⟨493, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_161 :
    b6r5cy_00_odBoxOk 5
      ⟨495, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_162 :
    b6r5cy_00_odBoxOk 5
      ⟨497, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_163 :
    b6r5cy_00_odBoxOk 5
      ⟨499, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_164 :
    b6r5cy_00_odBoxOk 5
      ⟨503, 507, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_165 :
    b6r5cy_00_odBoxOk 5
      ⟨507, 511, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_166 :
    b6r5cy_00_odBoxOk 5
      ⟨511, 515, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_167 :
    b6r5cy_00_odBoxOk 5
      ⟨515, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_168 :
    b6r5cy_00_odBoxOk 5
      ⟨519, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_169 :
    b6r5cy_00_odBoxOk 5
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_170 :
    b6r5cy_00_odBoxOk 5
      ⟨527, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_171 :
    b6r5cy_00_odBoxOk 5
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_172 :
    b6r5cy_00_odBoxOk 5
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_173 :
    b6r5cy_00_odBoxOk 5
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_174 :
    b6r5cy_00_odBoxOk 5
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_175 :
    b6r5cy_00_odBoxOk 5
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_176 :
    b6r5cy_00_odBoxOk 5
      ⟨551, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_177 :
    b6r5cy_00_odBoxOk 5
      ⟨555, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_178 :
    b6r5cy_00_odBoxOk 5
      ⟨563, 571, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_179 :
    b6r5cy_00_odBoxOk 5
      ⟨571, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_180 :
    b6r5cy_00_odBoxOk 5
      ⟨579, 587, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_181 :
    b6r5cy_00_odBoxOk 5
      ⟨587, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_182 :
    b6r5cy_00_odBoxOk 5
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_183 :
    b6r5cy_00_odBoxOk 5
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_184 :
    b6r5cy_00_odBoxOk 5
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_185 :
    b6r5cy_00_odBoxOk 5
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_186 :
    b6r5cy_00_odBoxOk 5
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_187 :
    b6r5cy_00_odBoxOk 5
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_188 :
    b6r5cy_00_odBoxOk 5
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_189 :
    b6r5cy_00_odBoxOk 5
      ⟨651, 659, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_190 :
    b6r5cy_00_odBoxOk 5
      ⟨659, 667, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_191 :
    b6r5cy_00_odBoxOk 5
      ⟨667, 675, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_192 :
    b6r5cy_00_odBoxOk 5
      ⟨675, 683, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_193 :
    b6r5cy_00_odBoxOk 5
      ⟨683, 691, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_194 :
    b6r5cy_00_odBoxOk 5
      ⟨691, 707, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_195 :
    b6r5cy_00_odBoxOk 5
      ⟨707, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_196 :
    b6r5cy_00_odBoxOk 5
      ⟨723, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_197 :
    b6r5cy_00_odBoxOk 5
      ⟨739, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_198 :
    b6r5cy_00_odBoxOk 5
      ⟨755, 771, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_199 :
    b6r5cy_00_odBoxOk 5
      ⟨771, 787, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_200 :
    b6r5cy_00_odBoxOk 5
      ⟨787, 803, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_201 :
    b6r5cy_00_odBoxOk 5
      ⟨803, 819, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_202 :
    b6r5cy_00_odBoxOk 5
      ⟨819, 835, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_203 :
    b6r5cy_00_odBoxOk 5
      ⟨835, 851, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_204 :
    b6r5cy_00_odBoxOk 5
      ⟨851, 867, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_205 :
    b6r5cy_00_odBoxOk 5
      ⟨867, 883, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_206 :
    b6r5cy_00_odBoxOk 5
      ⟨883, 899, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_207 :
    b6r5cy_00_odBoxOk 5
      ⟨899, 915, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_208 :
    b6r5cy_00_odBoxOk 5
      ⟨915, 931, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_209 :
    b6r5cy_00_odBoxOk 5
      ⟨931, 947, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_210 :
    b6r5cy_00_odBoxOk 5
      ⟨947, 963, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_211 :
    b6r5cy_00_odBoxOk 5
      ⟨963, 979, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_212 :
    b6r5cy_00_odBoxOk 5
      ⟨979, 1011, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_213 :
    b6r5cy_00_odBoxOk 5
      ⟨1011, 1043, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_214 :
    b6r5cy_00_odBoxOk 5
      ⟨1043, 1075, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_215 :
    b6r5cy_00_odBoxOk 5
      ⟨1075, 1107, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_216 :
    b6r5cy_00_odBoxOk 5
      ⟨1107, 1139, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_217 :
    b6r5cy_00_odBoxOk 5
      ⟨1139, 1171, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_218 :
    b6r5cy_00_odBoxOk 5
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_219 :
    b6r5cy_00_odBoxOk 5
      ⟨1203, 1235, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_220 :
    b6r5cy_00_odBoxOk 5
      ⟨1235, 1267, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_221 :
    b6r5cy_00_odBoxOk 5
      ⟨1267, 1299, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_222 :
    b6r5cy_00_odBoxOk 5
      ⟨1299, 1331, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_223 :
    b6r5cy_00_odBoxOk 5
      ⟨1331, 1363, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_224 :
    b6r5cy_00_odBoxOk 5
      ⟨1363, 1395, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_225 :
    b6r5cy_00_odBoxOk 5
      ⟨1395, 1427, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_226 :
    b6r5cy_00_odBoxOk 5
      ⟨1427, 1459, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_227 :
    b6r5cy_00_odBoxOk 5
      ⟨1459, 1491, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_228 :
    b6r5cy_00_odBoxOk 5
      ⟨1491, 1523, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_229 :
    b6r5cy_00_odBoxOk 5
      ⟨1523, 1587, 64, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_230 :
    b6r5cy_00_odBoxOk 5
      ⟨1587, 1651, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_231 :
    b6r5cy_00_odBoxOk 5
      ⟨1651, 1715, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_232 :
    b6r5cy_00_odBoxOk 5
      ⟨1715, 1779, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_233 :
    b6r5cy_00_odBoxOk 5
      ⟨1779, 1843, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_234 :
    b6r5cy_00_odBoxOk 5
      ⟨1843, 1907, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_235 :
    b6r5cy_00_odBoxOk 5
      ⟨1907, 1971, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_236 :
    b6r5cy_00_odBoxOk 5
      ⟨1971, 2035, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_237 :
    b6r5cy_00_odBoxOk 5
      ⟨2035, 2099, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_238 :
    b6r5cy_00_odBoxOk 5
      ⟨2099, 2163, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_239 :
    b6r5cy_00_odBoxOk 5
      ⟨2163, 2227, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_240 :
    b6r5cy_00_odBoxOk 5
      ⟨2227, 2291, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_241 :
    b6r5cy_00_odBoxOk 5
      ⟨2291, 2355, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_242 :
    b6r5cy_00_odBoxOk 5
      ⟨2355, 2419, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_243 :
    b6r5cy_00_odBoxOk 5
      ⟨2419, 2483, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_244 :
    b6r5cy_00_odBoxOk 5
      ⟨2483, 2547, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_245 :
    b6r5cy_00_odBoxOk 5
      ⟨2547, 2611, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_246 :
    b6r5cy_00_odBoxOk 5
      ⟨2611, 2675, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_247 :
    b6r5cy_00_odBoxOk 5
      ⟨2675, 2803, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_248 :
    b6r5cy_00_odBoxOk 5
      ⟨2803, 2931, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_249 :
    b6r5cy_00_odBoxOk 5
      ⟨2931, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 5
      48 1
      1715 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 5
      48 1
      6 1 (b6r5cy_00_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_59 <|
  hr
private theorem b6r5cy_00_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 5
      48 1
      1810 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 5
      48 1
      1715 256 (b6r5cy_00_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_119 <|
  hr
private theorem b6r5cy_00_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 5
      48 1
      579 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 5
      48 1
      1810 256 (b6r5cy_00_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_179 <|
  hr
private theorem b6r5cy_00_od5_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 5
      48 1
      2227 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 5
      48 1
      579 64 (b6r5cy_00_od5_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_239 <|
  hr
private theorem b6r5cy_00_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 5
      48 1
      2227 64 b6r5cy_00_od5_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od5_249 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5cy_00_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 5
      48 1
      6 1 b6r5cy_00_od5_boxes = true :=
  b6r5cy_00_od5_ok_s0 <|
  b6r5cy_00_od5_ok_s1 <|
  b6r5cy_00_od5_ok_s2 <|
  b6r5cy_00_od5_ok_s3 <|
  b6r5cy_00_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
