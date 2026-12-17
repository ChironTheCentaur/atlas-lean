/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A02aCore

/-!
# Mixed Odd Chunk 5 for `[0.51735,0.517525]x[1.3975,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r2a_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_02a_od5_0 :
    b6r2a_02a_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_1 :
    b6r2a_02a_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_2 :
    b6r2a_02a_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_3 :
    b6r2a_02a_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_4 :
    b6r2a_02a_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_5 :
    b6r2a_02a_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_6 :
    b6r2a_02a_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_7 :
    b6r2a_02a_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_8 :
    b6r2a_02a_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_9 :
    b6r2a_02a_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_10 :
    b6r2a_02a_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_11 :
    b6r2a_02a_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_12 :
    b6r2a_02a_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_13 :
    b6r2a_02a_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_14 :
    b6r2a_02a_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_15 :
    b6r2a_02a_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_16 :
    b6r2a_02a_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_17 :
    b6r2a_02a_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_18 :
    b6r2a_02a_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_19 :
    b6r2a_02a_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_20 :
    b6r2a_02a_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_21 :
    b6r2a_02a_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_22 :
    b6r2a_02a_odBoxOk 5
      ⟨837, 838, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_23 :
    b6r2a_02a_odBoxOk 5
      ⟨838, 839, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_24 :
    b6r2a_02a_odBoxOk 5
      ⟨839, 840, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_25 :
    b6r2a_02a_odBoxOk 5
      ⟨840, 841, 128, 42, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_26 :
    b6r2a_02a_odBoxOk 5
      ⟨1682, 1683, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_27 :
    b6r2a_02a_odBoxOk 5
      ⟨1683, 1684, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_28 :
    b6r2a_02a_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_29 :
    b6r2a_02a_odBoxOk 5
      ⟨1685, 1686, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_30 :
    b6r2a_02a_odBoxOk 5
      ⟨1686, 1687, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_31 :
    b6r2a_02a_odBoxOk 5
      ⟨1687, 1688, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_32 :
    b6r2a_02a_odBoxOk 5
      ⟨1688, 1689, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_33 :
    b6r2a_02a_odBoxOk 5
      ⟨1689, 1690, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_34 :
    b6r2a_02a_odBoxOk 5
      ⟨1690, 1691, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_35 :
    b6r2a_02a_odBoxOk 5
      ⟨1691, 1692, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_36 :
    b6r2a_02a_odBoxOk 5
      ⟨1692, 1693, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_37 :
    b6r2a_02a_odBoxOk 5
      ⟨1693, 1694, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_38 :
    b6r2a_02a_odBoxOk 5
      ⟨1694, 1695, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_39 :
    b6r2a_02a_odBoxOk 5
      ⟨1695, 1696, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_40 :
    b6r2a_02a_odBoxOk 5
      ⟨1696, 1697, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_41 :
    b6r2a_02a_odBoxOk 5
      ⟨1697, 1698, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_42 :
    b6r2a_02a_odBoxOk 5
      ⟨1698, 1699, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_43 :
    b6r2a_02a_odBoxOk 5
      ⟨1699, 1700, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_44 :
    b6r2a_02a_odBoxOk 5
      ⟨1700, 1701, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_45 :
    b6r2a_02a_odBoxOk 5
      ⟨1701, 1702, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_46 :
    b6r2a_02a_odBoxOk 5
      ⟨1702, 1703, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_47 :
    b6r2a_02a_odBoxOk 5
      ⟨1703, 1704, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_48 :
    b6r2a_02a_odBoxOk 5
      ⟨1704, 1705, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_49 :
    b6r2a_02a_odBoxOk 5
      ⟨1705, 1707, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_50 :
    b6r2a_02a_odBoxOk 5
      ⟨1707, 1709, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_51 :
    b6r2a_02a_odBoxOk 5
      ⟨1709, 1711, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_52 :
    b6r2a_02a_odBoxOk 5
      ⟨1711, 1713, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_53 :
    b6r2a_02a_odBoxOk 5
      ⟨1713, 1715, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_54 :
    b6r2a_02a_odBoxOk 5
      ⟨1715, 1717, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_55 :
    b6r2a_02a_odBoxOk 5
      ⟨1717, 1719, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_56 :
    b6r2a_02a_odBoxOk 5
      ⟨1719, 1721, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_57 :
    b6r2a_02a_odBoxOk 5
      ⟨1721, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_58 :
    b6r2a_02a_odBoxOk 5
      ⟨1723, 1725, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_59 :
    b6r2a_02a_odBoxOk 5
      ⟨1725, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_60 :
    b6r2a_02a_odBoxOk 5
      ⟨1727, 1729, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_61 :
    b6r2a_02a_odBoxOk 5
      ⟨1729, 1731, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_62 :
    b6r2a_02a_odBoxOk 5
      ⟨1731, 1733, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_63 :
    b6r2a_02a_odBoxOk 5
      ⟨1733, 1735, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_64 :
    b6r2a_02a_odBoxOk 5
      ⟨1735, 1737, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_65 :
    b6r2a_02a_odBoxOk 5
      ⟨1737, 1739, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_66 :
    b6r2a_02a_odBoxOk 5
      ⟨1739, 1741, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_67 :
    b6r2a_02a_odBoxOk 5
      ⟨1741, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_68 :
    b6r2a_02a_odBoxOk 5
      ⟨1743, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_69 :
    b6r2a_02a_odBoxOk 5
      ⟨1745, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_70 :
    b6r2a_02a_odBoxOk 5
      ⟨1747, 1749, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_71 :
    b6r2a_02a_odBoxOk 5
      ⟨1749, 1751, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_72 :
    b6r2a_02a_odBoxOk 5
      ⟨1751, 1753, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_73 :
    b6r2a_02a_odBoxOk 5
      ⟨1753, 1755, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_74 :
    b6r2a_02a_odBoxOk 5
      ⟨1755, 1757, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_75 :
    b6r2a_02a_odBoxOk 5
      ⟨1757, 1759, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_76 :
    b6r2a_02a_odBoxOk 5
      ⟨1759, 1761, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_77 :
    b6r2a_02a_odBoxOk 5
      ⟨1761, 1763, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_78 :
    b6r2a_02a_odBoxOk 5
      ⟨1763, 1765, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_79 :
    b6r2a_02a_odBoxOk 5
      ⟨1765, 1767, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_80 :
    b6r2a_02a_odBoxOk 5
      ⟨1767, 1769, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_81 :
    b6r2a_02a_odBoxOk 5
      ⟨1769, 1771, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_82 :
    b6r2a_02a_odBoxOk 5
      ⟨1771, 1773, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_83 :
    b6r2a_02a_odBoxOk 5
      ⟨1773, 1775, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_84 :
    b6r2a_02a_odBoxOk 5
      ⟨1775, 1777, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_85 :
    b6r2a_02a_odBoxOk 5
      ⟨1777, 1779, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_86 :
    b6r2a_02a_odBoxOk 5
      ⟨1779, 1781, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_87 :
    b6r2a_02a_odBoxOk 5
      ⟨1781, 1783, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_88 :
    b6r2a_02a_odBoxOk 5
      ⟨1783, 1785, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_89 :
    b6r2a_02a_odBoxOk 5
      ⟨1785, 1786, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_90 :
    b6r2a_02a_odBoxOk 5
      ⟨1786, 1787, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_91 :
    b6r2a_02a_odBoxOk 5
      ⟨1787, 1788, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_92 :
    b6r2a_02a_odBoxOk 5
      ⟨1788, 1789, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_93 :
    b6r2a_02a_odBoxOk 5
      ⟨1789, 1790, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_94 :
    b6r2a_02a_odBoxOk 5
      ⟨1790, 1791, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_95 :
    b6r2a_02a_odBoxOk 5
      ⟨1791, 1792, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_96 :
    b6r2a_02a_odBoxOk 5
      ⟨1792, 1793, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_97 :
    b6r2a_02a_odBoxOk 5
      ⟨1793, 1794, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_98 :
    b6r2a_02a_odBoxOk 5
      ⟨1794, 1795, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_99 :
    b6r2a_02a_odBoxOk 5
      ⟨1795, 1796, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_100 :
    b6r2a_02a_odBoxOk 5
      ⟨1796, 1797, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_101 :
    b6r2a_02a_odBoxOk 5
      ⟨1797, 1798, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_102 :
    b6r2a_02a_odBoxOk 5
      ⟨899, 900, 128, 41, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_103 :
    b6r2a_02a_odBoxOk 5
      ⟨900, 901, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_104 :
    b6r2a_02a_odBoxOk 5
      ⟨901, 902, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_105 :
    b6r2a_02a_odBoxOk 5
      ⟨902, 903, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_106 :
    b6r2a_02a_odBoxOk 5
      ⟨903, 904, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_107 :
    b6r2a_02a_odBoxOk 5
      ⟨904, 905, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_108 :
    b6r2a_02a_odBoxOk 5
      ⟨905, 906, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_109 :
    b6r2a_02a_odBoxOk 5
      ⟨906, 907, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_110 :
    b6r2a_02a_odBoxOk 5
      ⟨907, 908, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_111 :
    b6r2a_02a_odBoxOk 5
      ⟨908, 909, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_112 :
    b6r2a_02a_odBoxOk 5
      ⟨909, 910, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_113 :
    b6r2a_02a_odBoxOk 5
      ⟨910, 911, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_114 :
    b6r2a_02a_odBoxOk 5
      ⟨911, 912, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_115 :
    b6r2a_02a_odBoxOk 5
      ⟨912, 913, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_116 :
    b6r2a_02a_odBoxOk 5
      ⟨913, 914, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_117 :
    b6r2a_02a_odBoxOk 5
      ⟨914, 915, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_118 :
    b6r2a_02a_odBoxOk 5
      ⟨915, 917, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_119 :
    b6r2a_02a_odBoxOk 5
      ⟨917, 919, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_120 :
    b6r2a_02a_odBoxOk 5
      ⟨919, 921, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_121 :
    b6r2a_02a_odBoxOk 5
      ⟨921, 923, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_122 :
    b6r2a_02a_odBoxOk 5
      ⟨923, 925, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_123 :
    b6r2a_02a_odBoxOk 5
      ⟨925, 927, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_124 :
    b6r2a_02a_odBoxOk 5
      ⟨927, 929, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_125 :
    b6r2a_02a_odBoxOk 5
      ⟨929, 931, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_126 :
    b6r2a_02a_odBoxOk 5
      ⟨931, 933, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_127 :
    b6r2a_02a_odBoxOk 5
      ⟨933, 935, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_128 :
    b6r2a_02a_odBoxOk 5
      ⟨935, 937, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_129 :
    b6r2a_02a_odBoxOk 5
      ⟨937, 939, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_130 :
    b6r2a_02a_odBoxOk 5
      ⟨939, 943, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_131 :
    b6r2a_02a_odBoxOk 5
      ⟨943, 947, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_132 :
    b6r2a_02a_odBoxOk 5
      ⟨947, 951, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_133 :
    b6r2a_02a_odBoxOk 5
      ⟨951, 955, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_134 :
    b6r2a_02a_odBoxOk 5
      ⟨955, 959, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_135 :
    b6r2a_02a_odBoxOk 5
      ⟨959, 963, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_136 :
    b6r2a_02a_odBoxOk 5
      ⟨963, 967, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_137 :
    b6r2a_02a_odBoxOk 5
      ⟨967, 971, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_138 :
    b6r2a_02a_odBoxOk 5
      ⟨971, 975, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_139 :
    b6r2a_02a_odBoxOk 5
      ⟨975, 979, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_140 :
    b6r2a_02a_odBoxOk 5
      ⟨979, 983, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_141 :
    b6r2a_02a_odBoxOk 5
      ⟨983, 987, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_142 :
    b6r2a_02a_odBoxOk 5
      ⟨987, 991, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_143 :
    b6r2a_02a_odBoxOk 5
      ⟨991, 999, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_144 :
    b6r2a_02a_odBoxOk 5
      ⟨999, 1007, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_145 :
    b6r2a_02a_odBoxOk 5
      ⟨1007, 1015, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_146 :
    b6r2a_02a_odBoxOk 5
      ⟨1015, 1023, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_147 :
    b6r2a_02a_odBoxOk 5
      ⟨1023, 1031, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_148 :
    b6r2a_02a_odBoxOk 5
      ⟨1031, 1039, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_149 :
    b6r2a_02a_odBoxOk 5
      ⟨1039, 1047, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_150 :
    b6r2a_02a_odBoxOk 5
      ⟨1047, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_151 :
    b6r2a_02a_odBoxOk 5
      ⟨1055, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_152 :
    b6r2a_02a_odBoxOk 5
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_153 :
    b6r2a_02a_odBoxOk 5
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_154 :
    b6r2a_02a_odBoxOk 5
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_155 :
    b6r2a_02a_odBoxOk 5
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_156 :
    b6r2a_02a_odBoxOk 5
      ⟨1095, 1103, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_157 :
    b6r2a_02a_odBoxOk 5
      ⟨1103, 1111, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_158 :
    b6r2a_02a_odBoxOk 5
      ⟨1111, 1127, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_159 :
    b6r2a_02a_odBoxOk 5
      ⟨1127, 1143, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_160 :
    b6r2a_02a_odBoxOk 5
      ⟨1143, 1159, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_161 :
    b6r2a_02a_odBoxOk 5
      ⟨1159, 1175, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_162 :
    b6r2a_02a_odBoxOk 5
      ⟨1175, 1191, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_163 :
    b6r2a_02a_odBoxOk 5
      ⟨1191, 1207, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_164 :
    b6r2a_02a_odBoxOk 5
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_165 :
    b6r2a_02a_odBoxOk 5
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_166 :
    b6r2a_02a_odBoxOk 5
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_167 :
    b6r2a_02a_odBoxOk 5
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_168 :
    b6r2a_02a_odBoxOk 5
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_169 :
    b6r2a_02a_odBoxOk 5
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_170 :
    b6r2a_02a_odBoxOk 5
      ⟨1303, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_171 :
    b6r2a_02a_odBoxOk 5
      ⟨1319, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_172 :
    b6r2a_02a_odBoxOk 5
      ⟨1335, 1351, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_173 :
    b6r2a_02a_odBoxOk 5
      ⟨1351, 1367, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_174 :
    b6r2a_02a_odBoxOk 5
      ⟨1367, 1383, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_175 :
    b6r2a_02a_odBoxOk 5
      ⟨1383, 1399, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_176 :
    b6r2a_02a_odBoxOk 5
      ⟨1399, 1415, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_177 :
    b6r2a_02a_odBoxOk 5
      ⟨1415, 1447, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_178 :
    b6r2a_02a_odBoxOk 5
      ⟨1447, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_179 :
    b6r2a_02a_odBoxOk 5
      ⟨1479, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_180 :
    b6r2a_02a_odBoxOk 5
      ⟨1511, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_181 :
    b6r2a_02a_odBoxOk 5
      ⟨1543, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_182 :
    b6r2a_02a_odBoxOk 5
      ⟨1575, 1607, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_183 :
    b6r2a_02a_odBoxOk 5
      ⟨1607, 1639, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_184 :
    b6r2a_02a_odBoxOk 5
      ⟨1639, 1671, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_185 :
    b6r2a_02a_odBoxOk 5
      ⟨1671, 1703, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_186 :
    b6r2a_02a_odBoxOk 5
      ⟨1703, 1735, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_187 :
    b6r2a_02a_odBoxOk 5
      ⟨1735, 1767, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_188 :
    b6r2a_02a_odBoxOk 5
      ⟨1767, 1799, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_189 :
    b6r2a_02a_odBoxOk 5
      ⟨1799, 1831, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_190 :
    b6r2a_02a_odBoxOk 5
      ⟨1831, 1863, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_191 :
    b6r2a_02a_odBoxOk 5
      ⟨1863, 1895, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_192 :
    b6r2a_02a_odBoxOk 5
      ⟨1895, 1927, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_193 :
    b6r2a_02a_odBoxOk 5
      ⟨1927, 1959, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_194 :
    b6r2a_02a_odBoxOk 5
      ⟨1959, 1991, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_195 :
    b6r2a_02a_odBoxOk 5
      ⟨1991, 2023, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_196 :
    b6r2a_02a_odBoxOk 5
      ⟨2023, 2055, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_197 :
    b6r2a_02a_odBoxOk 5
      ⟨2055, 2087, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_198 :
    b6r2a_02a_odBoxOk 5
      ⟨2087, 2151, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_199 :
    b6r2a_02a_odBoxOk 5
      ⟨2151, 2215, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_200 :
    b6r2a_02a_odBoxOk 5
      ⟨2215, 2279, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_201 :
    b6r2a_02a_odBoxOk 5
      ⟨2279, 2343, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_202 :
    b6r2a_02a_odBoxOk 5
      ⟨2343, 2407, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_203 :
    b6r2a_02a_odBoxOk 5
      ⟨2407, 2471, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_204 :
    b6r2a_02a_odBoxOk 5
      ⟨2471, 2535, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_205 :
    b6r2a_02a_odBoxOk 5
      ⟨2535, 2599, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_206 :
    b6r2a_02a_odBoxOk 5
      ⟨2599, 2663, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_207 :
    b6r2a_02a_odBoxOk 5
      ⟨2663, 2727, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_208 :
    b6r2a_02a_odBoxOk 5
      ⟨2727, 2791, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_209 :
    b6r2a_02a_odBoxOk 5
      ⟨2791, 2855, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_210 :
    b6r2a_02a_odBoxOk 5
      ⟨2855, 2919, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_211 :
    b6r2a_02a_odBoxOk 5
      ⟨2919, 2983, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_212 :
    b6r2a_02a_odBoxOk 5
      ⟨2983, 3047, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_213 :
    b6r2a_02a_odBoxOk 5
      ⟨3047, 3111, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_214 :
    b6r2a_02a_odBoxOk 5
      ⟨3111, 3175, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_215 :
    b6r2a_02a_odBoxOk 5
      ⟨3175, 3303, 128, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_216 :
    b6r2a_02a_odBoxOk 5
      ⟨3303, 3431, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_217 :
    b6r2a_02a_odBoxOk 5
      ⟨3431, 3559, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_218 :
    b6r2a_02a_odBoxOk 5
      ⟨3559, 3687, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_219 :
    b6r2a_02a_odBoxOk 5
      ⟨3687, 3815, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_220 :
    b6r2a_02a_odBoxOk 5
      ⟨3815, 3943, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_221 :
    b6r2a_02a_odBoxOk 5
      ⟨3943, 4071, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_222 :
    b6r2a_02a_odBoxOk 5
      ⟨4071, 4199, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_223 :
    b6r2a_02a_odBoxOk 5
      ⟨4199, 4327, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_224 :
    b6r2a_02a_odBoxOk 5
      ⟨4327, 4455, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_225 :
    b6r2a_02a_odBoxOk 5
      ⟨4455, 4583, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_226 :
    b6r2a_02a_odBoxOk 5
      ⟨4583, 4711, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_227 :
    b6r2a_02a_odBoxOk 5
      ⟨4711, 4839, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_228 :
    b6r2a_02a_odBoxOk 5
      ⟨4839, 4967, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_229 :
    b6r2a_02a_odBoxOk 5
      ⟨4967, 5095, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_230 :
    b6r2a_02a_odBoxOk 5
      ⟨5095, 5223, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_231 :
    b6r2a_02a_odBoxOk 5
      ⟨5223, 5351, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_232 :
    b6r2a_02a_odBoxOk 5
      ⟨5351, 5607, 128, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_233 :
    b6r2a_02a_odBoxOk 5
      ⟨5607, 5863, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_234 :
    b6r2a_02a_odBoxOk 5
      ⟨5863, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_pPos b6r2a_02a_pNeg b6r2a_02a_pPosCol b6r2a_02a_pNegCol
      20694 20701 55900 55920 40000 5
      48 1
      1727 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_pPos b6r2a_02a_pNeg b6r2a_02a_pPosCol b6r2a_02a_pNegCol
      20694 20701 55900 55920 40000 5
      48 1
      6 1 (b6r2a_02a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_59 <|
  hr
private theorem b6r2a_02a_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_pPos b6r2a_02a_pNeg b6r2a_02a_pPosCol b6r2a_02a_pNegCol
      20694 20701 55900 55920 40000 5
      48 1
      919 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_pPos b6r2a_02a_pNeg b6r2a_02a_pPosCol b6r2a_02a_pNegCol
      20694 20701 55900 55920 40000 5
      48 1
      1727 256 (b6r2a_02a_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_119 <|
  hr
private theorem b6r2a_02a_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_pPos b6r2a_02a_pNeg b6r2a_02a_pPosCol b6r2a_02a_pNegCol
      20694 20701 55900 55920 40000 5
      48 1
      1511 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_pPos b6r2a_02a_pNeg b6r2a_02a_pPosCol b6r2a_02a_pNegCol
      20694 20701 55900 55920 40000 5
      48 1
      919 128 (b6r2a_02a_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_179 <|
  hr
private theorem b6r2a_02a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_pPos b6r2a_02a_pNeg b6r2a_02a_pPosCol b6r2a_02a_pNegCol
      20694 20701 55900 55920 40000 5
      48 1
      1511 128 b6r2a_02a_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_od5_234 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2a_02a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_pPos b6r2a_02a_pNeg b6r2a_02a_pPosCol b6r2a_02a_pNegCol
      20694 20701 55900 55920 40000 5
      48 1
      6 1 b6r2a_02a_od5_boxes = true :=
  b6r2a_02a_od5_ok_s0 <|
  b6r2a_02a_od5_ok_s1 <|
  b6r2a_02a_od5_ok_s2 <|
  b6r2a_02a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
