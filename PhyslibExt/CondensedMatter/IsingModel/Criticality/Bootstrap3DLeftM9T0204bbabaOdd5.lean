/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbabaCore

/-!
# Mixed Odd Chunk 5 for `[0.516875,0.517]x[1.386,1.386125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t02_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04bbaba_od5_0 :
    m9t02_04bbaba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_1 :
    m9t02_04bbaba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_2 :
    m9t02_04bbaba_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_3 :
    m9t02_04bbaba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_4 :
    m9t02_04bbaba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_5 :
    m9t02_04bbaba_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_6 :
    m9t02_04bbaba_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_7 :
    m9t02_04bbaba_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_8 :
    m9t02_04bbaba_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_9 :
    m9t02_04bbaba_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_10 :
    m9t02_04bbaba_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_11 :
    m9t02_04bbaba_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_12 :
    m9t02_04bbaba_odBoxOk 5
      ⟨818, 819, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_13 :
    m9t02_04bbaba_odBoxOk 5
      ⟨819, 820, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_14 :
    m9t02_04bbaba_odBoxOk 5
      ⟨820, 821, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_15 :
    m9t02_04bbaba_odBoxOk 5
      ⟨821, 822, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_16 :
    m9t02_04bbaba_odBoxOk 5
      ⟨822, 823, 128, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_17 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1646, 1647, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_18 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1647, 1648, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_19 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1648, 1649, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_20 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1649, 1650, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_21 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1650, 1651, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_22 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1651, 1652, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_23 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1652, 1653, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_24 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1653, 1654, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_25 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1654, 1655, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_26 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1655, 1657, 256, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_27 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1657, 1659, 256, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_28 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1659, 1661, 256, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_29 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1661, 1663, 256, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_30 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1663, 1665, 256, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_31 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1665, 1667, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_32 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1667, 1669, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_33 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1669, 1671, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_34 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1671, 1673, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_35 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1673, 1675, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_36 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1675, 1677, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_37 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1677, 1679, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_38 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1679, 1681, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_39 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1681, 1685, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_40 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1685, 1689, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_41 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1689, 1693, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_42 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1693, 1697, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_43 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1697, 1701, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_44 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1701, 1705, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_45 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1705, 1709, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_46 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1709, 1713, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_47 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1713, 1717, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_48 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1717, 1721, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_49 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1721, 1725, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_50 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1725, 1729, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_51 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1729, 1733, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_52 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1733, 1737, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_53 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1737, 1741, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_54 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1741, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_55 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1745, 1747, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_56 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1747, 1749, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_57 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1749, 1751, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_58 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1751, 1753, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_59 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1753, 1755, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_60 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1755, 1757, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_61 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1757, 1759, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_62 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1759, 1761, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_63 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1761, 1763, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_64 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1763, 1765, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_65 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1765, 1767, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_66 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1767, 1768, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_67 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1768, 1769, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_68 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1769, 1770, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_69 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1770, 1771, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_70 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1771, 1772, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_71 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1772, 1773, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_72 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1773, 1774, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_73 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1774, 1775, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_74 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1775, 1776, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_75 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1776, 1777, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_76 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1777, 1778, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_77 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1778, 1779, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_78 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1779, 1780, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_79 :
    m9t02_04bbaba_odBoxOk 5
      ⟨890, 891, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_80 :
    m9t02_04bbaba_odBoxOk 5
      ⟨891, 892, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_81 :
    m9t02_04bbaba_odBoxOk 5
      ⟨892, 893, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_82 :
    m9t02_04bbaba_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_83 :
    m9t02_04bbaba_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_84 :
    m9t02_04bbaba_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_85 :
    m9t02_04bbaba_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_86 :
    m9t02_04bbaba_odBoxOk 5
      ⟨897, 899, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_87 :
    m9t02_04bbaba_odBoxOk 5
      ⟨899, 901, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_88 :
    m9t02_04bbaba_odBoxOk 5
      ⟨901, 903, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_89 :
    m9t02_04bbaba_odBoxOk 5
      ⟨903, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_90 :
    m9t02_04bbaba_odBoxOk 5
      ⟨905, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_91 :
    m9t02_04bbaba_odBoxOk 5
      ⟨907, 909, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_92 :
    m9t02_04bbaba_odBoxOk 5
      ⟨909, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_93 :
    m9t02_04bbaba_odBoxOk 5
      ⟨911, 915, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_94 :
    m9t02_04bbaba_odBoxOk 5
      ⟨915, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_95 :
    m9t02_04bbaba_odBoxOk 5
      ⟨919, 923, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_96 :
    m9t02_04bbaba_odBoxOk 5
      ⟨923, 927, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_97 :
    m9t02_04bbaba_odBoxOk 5
      ⟨927, 931, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_98 :
    m9t02_04bbaba_odBoxOk 5
      ⟨931, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_99 :
    m9t02_04bbaba_odBoxOk 5
      ⟨935, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_100 :
    m9t02_04bbaba_odBoxOk 5
      ⟨939, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_101 :
    m9t02_04bbaba_odBoxOk 5
      ⟨943, 951, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_102 :
    m9t02_04bbaba_odBoxOk 5
      ⟨951, 959, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_103 :
    m9t02_04bbaba_odBoxOk 5
      ⟨959, 967, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_104 :
    m9t02_04bbaba_odBoxOk 5
      ⟨967, 975, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_105 :
    m9t02_04bbaba_odBoxOk 5
      ⟨975, 983, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_106 :
    m9t02_04bbaba_odBoxOk 5
      ⟨983, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_107 :
    m9t02_04bbaba_odBoxOk 5
      ⟨991, 999, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_108 :
    m9t02_04bbaba_odBoxOk 5
      ⟨999, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_109 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1007, 1023, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_110 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1023, 1039, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_111 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1039, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_112 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1055, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_113 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1071, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_114 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_115 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_116 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_117 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1135, 1151, 128, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_118 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1151, 1167, 128, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_119 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1167, 1199, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_120 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1199, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_121 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1231, 1263, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_122 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1263, 1295, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_123 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1295, 1327, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_124 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1327, 1359, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_125 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1359, 1391, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_126 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1391, 1423, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_127 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1423, 1455, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_128 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1455, 1487, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_129 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1487, 1519, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_130 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1519, 1551, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_131 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1551, 1583, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_132 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1583, 1615, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_133 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1615, 1647, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_134 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1647, 1711, 128, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_135 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1711, 1775, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_136 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1775, 1839, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_137 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1839, 1903, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_138 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1903, 1967, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_139 :
    m9t02_04bbaba_odBoxOk 5
      ⟨1967, 2031, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_140 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2031, 2095, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_141 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2095, 2159, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_142 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2159, 2223, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_143 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2223, 2287, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_144 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2287, 2351, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_145 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2351, 2415, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_146 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2415, 2479, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_147 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2479, 2543, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_148 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2543, 2607, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_149 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2607, 2671, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_150 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2671, 2799, 128, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_151 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2799, 2927, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_152 :
    m9t02_04bbaba_odBoxOk 5
      ⟨2927, 3055, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_153 :
    m9t02_04bbaba_odBoxOk 5
      ⟨3055, 3183, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_154 :
    m9t02_04bbaba_odBoxOk 5
      ⟨3183, 3311, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_155 :
    m9t02_04bbaba_odBoxOk 5
      ⟨3311, 3439, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_156 :
    m9t02_04bbaba_odBoxOk 5
      ⟨3439, 3567, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_157 :
    m9t02_04bbaba_odBoxOk 5
      ⟨3567, 3695, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_158 :
    m9t02_04bbaba_odBoxOk 5
      ⟨3695, 3823, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_159 :
    m9t02_04bbaba_odBoxOk 5
      ⟨3823, 3951, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_160 :
    m9t02_04bbaba_odBoxOk 5
      ⟨3951, 4079, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_161 :
    m9t02_04bbaba_odBoxOk 5
      ⟨4079, 4207, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_162 :
    m9t02_04bbaba_odBoxOk 5
      ⟨4207, 4335, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_163 :
    m9t02_04bbaba_odBoxOk 5
      ⟨4335, 4591, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_164 :
    m9t02_04bbaba_odBoxOk 5
      ⟨4591, 4847, 128, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_165 :
    m9t02_04bbaba_odBoxOk 5
      ⟨4847, 5103, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_166 :
    m9t02_04bbaba_odBoxOk 5
      ⟨5103, 5359, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_167 :
    m9t02_04bbaba_odBoxOk 5
      ⟨5359, 5615, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_168 :
    m9t02_04bbaba_odBoxOk 5
      ⟨5615, 5871, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_169 :
    m9t02_04bbaba_odBoxOk 5
      ⟨5871, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 5
      48 1
      1755 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 5
      48 1
      6 1 (m9t02_04bbaba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_59 <|
  hr
private theorem m9t02_04bbaba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 5
      48 1
      1199 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 5
      48 1
      1755 256 (m9t02_04bbaba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_119 <|
  hr
private theorem m9t02_04bbaba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 5
      48 1
      1199 128 m9t02_04bbaba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od5_169 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_04bbaba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 5
      48 1
      6 1 m9t02_04bbaba_od5_boxes = true :=
  m9t02_04bbaba_od5_ok_s0 <|
  m9t02_04bbaba_od5_ok_s1 <|
  m9t02_04bbaba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
