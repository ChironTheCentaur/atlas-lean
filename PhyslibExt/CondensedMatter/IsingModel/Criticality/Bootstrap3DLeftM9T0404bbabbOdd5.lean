/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbabbCore

/-!
# Mixed Odd Chunk 5 for `[0.516875,0.517]x[1.390125,1.39025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t04_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbabb_od5_0 :
    m9t04_04bbabb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_1 :
    m9t04_04bbabb_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_2 :
    m9t04_04bbabb_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_3 :
    m9t04_04bbabb_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_4 :
    m9t04_04bbabb_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_5 :
    m9t04_04bbabb_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_6 :
    m9t04_04bbabb_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_7 :
    m9t04_04bbabb_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_8 :
    m9t04_04bbabb_odBoxOk 5
      ⟨203, 204, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_9 :
    m9t04_04bbabb_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_10 :
    m9t04_04bbabb_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_11 :
    m9t04_04bbabb_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_12 :
    m9t04_04bbabb_odBoxOk 5
      ⟨411, 412, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_13 :
    m9t04_04bbabb_odBoxOk 5
      ⟨824, 825, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_14 :
    m9t04_04bbabb_odBoxOk 5
      ⟨825, 826, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_15 :
    m9t04_04bbabb_odBoxOk 5
      ⟨826, 827, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_16 :
    m9t04_04bbabb_odBoxOk 5
      ⟨827, 828, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_17 :
    m9t04_04bbabb_odBoxOk 5
      ⟨828, 829, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_18 :
    m9t04_04bbabb_odBoxOk 5
      ⟨829, 830, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_19 :
    m9t04_04bbabb_odBoxOk 5
      ⟨830, 831, 128, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_20 :
    m9t04_04bbabb_odBoxOk 5
      ⟨831, 832, 128, 42, 20, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_21 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1664, 1665, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_22 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1665, 1666, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_23 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1666, 1667, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_24 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1667, 1668, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_25 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1668, 1669, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_26 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1669, 1670, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_27 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1670, 1671, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_28 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1671, 1672, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_29 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1672, 1673, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_30 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1673, 1675, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_31 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1675, 1677, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_32 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1677, 1679, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_33 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1679, 1681, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_34 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1681, 1683, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_35 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1683, 1685, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_36 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1685, 1687, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_37 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1687, 1689, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_38 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1689, 1691, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_39 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1691, 1693, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_40 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1693, 1695, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_41 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1695, 1697, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_42 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1697, 1699, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_43 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1699, 1703, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_44 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1703, 1707, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_45 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1707, 1711, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_46 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1711, 1715, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_47 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1715, 1719, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_48 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1719, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_49 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1723, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_50 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1727, 1731, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_51 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1731, 1735, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_52 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1735, 1739, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_53 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1739, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_54 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1743, 1745, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_55 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1745, 1747, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_56 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1747, 1749, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_57 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1749, 1751, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_58 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1751, 1753, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_59 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1753, 1755, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_60 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1755, 1757, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_61 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1757, 1759, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_62 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1759, 1761, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_63 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1761, 1763, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_64 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1763, 1765, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_65 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1765, 1767, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_66 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1767, 1769, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_67 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1769, 1771, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_68 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1771, 1772, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_69 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1772, 1773, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_70 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1773, 1774, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_71 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1774, 1775, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_72 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1775, 1776, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_73 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1776, 1777, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_74 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1777, 1778, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_75 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1778, 1779, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_76 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1779, 1780, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_77 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1780, 1781, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_78 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1781, 1782, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_79 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1782, 1783, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_80 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1783, 1784, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_81 :
    m9t04_04bbabb_odBoxOk 5
      ⟨892, 893, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_82 :
    m9t04_04bbabb_odBoxOk 5
      ⟨893, 894, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_83 :
    m9t04_04bbabb_odBoxOk 5
      ⟨894, 895, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_84 :
    m9t04_04bbabb_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_85 :
    m9t04_04bbabb_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_86 :
    m9t04_04bbabb_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_87 :
    m9t04_04bbabb_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_88 :
    m9t04_04bbabb_odBoxOk 5
      ⟨899, 901, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_89 :
    m9t04_04bbabb_odBoxOk 5
      ⟨901, 903, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_90 :
    m9t04_04bbabb_odBoxOk 5
      ⟨903, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_91 :
    m9t04_04bbabb_odBoxOk 5
      ⟨905, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_92 :
    m9t04_04bbabb_odBoxOk 5
      ⟨907, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_93 :
    m9t04_04bbabb_odBoxOk 5
      ⟨909, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_94 :
    m9t04_04bbabb_odBoxOk 5
      ⟨911, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_95 :
    m9t04_04bbabb_odBoxOk 5
      ⟨913, 915, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_96 :
    m9t04_04bbabb_odBoxOk 5
      ⟨915, 919, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_97 :
    m9t04_04bbabb_odBoxOk 5
      ⟨919, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_98 :
    m9t04_04bbabb_odBoxOk 5
      ⟨923, 927, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_99 :
    m9t04_04bbabb_odBoxOk 5
      ⟨927, 931, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_100 :
    m9t04_04bbabb_odBoxOk 5
      ⟨931, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_101 :
    m9t04_04bbabb_odBoxOk 5
      ⟨935, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_102 :
    m9t04_04bbabb_odBoxOk 5
      ⟨939, 943, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_103 :
    m9t04_04bbabb_odBoxOk 5
      ⟨943, 947, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_104 :
    m9t04_04bbabb_odBoxOk 5
      ⟨947, 955, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_105 :
    m9t04_04bbabb_odBoxOk 5
      ⟨955, 963, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_106 :
    m9t04_04bbabb_odBoxOk 5
      ⟨963, 971, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_107 :
    m9t04_04bbabb_odBoxOk 5
      ⟨971, 979, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_108 :
    m9t04_04bbabb_odBoxOk 5
      ⟨979, 987, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_109 :
    m9t04_04bbabb_odBoxOk 5
      ⟨987, 995, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_110 :
    m9t04_04bbabb_odBoxOk 5
      ⟨995, 1003, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_111 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1003, 1011, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_112 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1011, 1027, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_113 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1027, 1043, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_114 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1043, 1059, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_115 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1059, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_116 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1075, 1091, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_117 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1091, 1107, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_118 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1107, 1123, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_119 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1123, 1139, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_120 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1139, 1155, 128, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_121 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1155, 1187, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_122 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1187, 1219, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_123 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1219, 1251, 128, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_124 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1251, 1283, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_125 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1283, 1315, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_126 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1315, 1347, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_127 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1347, 1379, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_128 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1379, 1411, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_129 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1411, 1443, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_130 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1443, 1475, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_131 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1475, 1507, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_132 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1507, 1539, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_133 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1539, 1603, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_134 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1603, 1667, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_135 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1667, 1731, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_136 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1731, 1795, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_137 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1795, 1859, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_138 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1859, 1923, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_139 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1923, 1987, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_140 :
    m9t04_04bbabb_odBoxOk 5
      ⟨1987, 2051, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_141 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2051, 2115, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_142 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2115, 2179, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_143 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2179, 2243, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_144 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2243, 2307, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_145 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2307, 2371, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_146 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2371, 2435, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_147 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2435, 2499, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_148 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2499, 2563, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_149 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2563, 2691, 128, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_150 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2691, 2819, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_151 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2819, 2947, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_152 :
    m9t04_04bbabb_odBoxOk 5
      ⟨2947, 3075, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_153 :
    m9t04_04bbabb_odBoxOk 5
      ⟨3075, 3203, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_154 :
    m9t04_04bbabb_odBoxOk 5
      ⟨3203, 3331, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_155 :
    m9t04_04bbabb_odBoxOk 5
      ⟨3331, 3459, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_156 :
    m9t04_04bbabb_odBoxOk 5
      ⟨3459, 3587, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_157 :
    m9t04_04bbabb_odBoxOk 5
      ⟨3587, 3715, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_158 :
    m9t04_04bbabb_odBoxOk 5
      ⟨3715, 3843, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_159 :
    m9t04_04bbabb_odBoxOk 5
      ⟨3843, 3971, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_160 :
    m9t04_04bbabb_odBoxOk 5
      ⟨3971, 4099, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_161 :
    m9t04_04bbabb_odBoxOk 5
      ⟨4099, 4227, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_162 :
    m9t04_04bbabb_odBoxOk 5
      ⟨4227, 4355, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_163 :
    m9t04_04bbabb_odBoxOk 5
      ⟨4355, 4611, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_164 :
    m9t04_04bbabb_odBoxOk 5
      ⟨4611, 4867, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_165 :
    m9t04_04bbabb_odBoxOk 5
      ⟨4867, 5123, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_166 :
    m9t04_04bbabb_odBoxOk 5
      ⟨5123, 5379, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_167 :
    m9t04_04bbabb_odBoxOk 5
      ⟨5379, 5635, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_168 :
    m9t04_04bbabb_odBoxOk 5
      ⟨11270, 11779, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_169 :
    m9t04_04bbabb_odBoxOk 5
      ⟨11779, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 5
      48 1
      1755 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 5
      48 1
      6 1 (m9t04_04bbabb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_59 <|
  hr
private theorem m9t04_04bbabb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 5
      48 1
      1139 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 5
      48 1
      1755 256 (m9t04_04bbabb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_119 <|
  hr
private theorem m9t04_04bbabb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 5
      48 1
      1139 128 m9t04_04bbabb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od5_169 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_04bbabb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 5
      48 1
      6 1 m9t04_04bbabb_od5_boxes = true :=
  m9t04_04bbabb_od5_ok_s0 <|
  m9t04_04bbabb_od5_ok_s1 <|
  m9t04_04bbabb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
