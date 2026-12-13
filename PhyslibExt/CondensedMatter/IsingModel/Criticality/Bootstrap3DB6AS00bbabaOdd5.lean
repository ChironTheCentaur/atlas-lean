/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabaCore

/-!
# Mixed Odd Chunk 5 for `[0.518312,0.5184]x[1.392,1.392125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6as_00bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00bbaba_od5_0 :
    b6as_00bbaba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_1 :
    b6as_00bbaba_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_2 :
    b6as_00bbaba_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_3 :
    b6as_00bbaba_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_4 :
    b6as_00bbaba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_5 :
    b6as_00bbaba_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_6 :
    b6as_00bbaba_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_7 :
    b6as_00bbaba_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_8 :
    b6as_00bbaba_odBoxOk 5
      ⟨203, 204, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_9 :
    b6as_00bbaba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_10 :
    b6as_00bbaba_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_11 :
    b6as_00bbaba_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_12 :
    b6as_00bbaba_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_13 :
    b6as_00bbaba_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_14 :
    b6as_00bbaba_odBoxOk 5
      ⟨413, 414, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_15 :
    b6as_00bbaba_odBoxOk 5
      ⟨828, 829, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_16 :
    b6as_00bbaba_odBoxOk 5
      ⟨829, 830, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_17 :
    b6as_00bbaba_odBoxOk 5
      ⟨830, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_18 :
    b6as_00bbaba_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_19 :
    b6as_00bbaba_odBoxOk 5
      ⟨1664, 1665, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_20 :
    b6as_00bbaba_odBoxOk 5
      ⟨1665, 1666, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_21 :
    b6as_00bbaba_odBoxOk 5
      ⟨1666, 1667, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_22 :
    b6as_00bbaba_odBoxOk 5
      ⟨1667, 1668, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_23 :
    b6as_00bbaba_odBoxOk 5
      ⟨1668, 1669, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_24 :
    b6as_00bbaba_odBoxOk 5
      ⟨1669, 1670, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_25 :
    b6as_00bbaba_odBoxOk 5
      ⟨1670, 1671, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_26 :
    b6as_00bbaba_odBoxOk 5
      ⟨1671, 1672, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_27 :
    b6as_00bbaba_odBoxOk 5
      ⟨1672, 1673, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_28 :
    b6as_00bbaba_odBoxOk 5
      ⟨1673, 1674, 256, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_29 :
    b6as_00bbaba_odBoxOk 5
      ⟨1674, 1675, 256, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_30 :
    b6as_00bbaba_odBoxOk 5
      ⟨1675, 1676, 256, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_31 :
    b6as_00bbaba_odBoxOk 5
      ⟨1676, 1677, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_32 :
    b6as_00bbaba_odBoxOk 5
      ⟨1677, 1678, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_33 :
    b6as_00bbaba_odBoxOk 5
      ⟨1678, 1679, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_34 :
    b6as_00bbaba_odBoxOk 5
      ⟨1679, 1680, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_35 :
    b6as_00bbaba_odBoxOk 5
      ⟨1680, 1681, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_36 :
    b6as_00bbaba_odBoxOk 5
      ⟨1681, 1682, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_37 :
    b6as_00bbaba_odBoxOk 5
      ⟨1682, 1683, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_38 :
    b6as_00bbaba_odBoxOk 5
      ⟨1683, 1684, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_39 :
    b6as_00bbaba_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_40 :
    b6as_00bbaba_odBoxOk 5
      ⟨1685, 1686, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_41 :
    b6as_00bbaba_odBoxOk 5
      ⟨1686, 1687, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_42 :
    b6as_00bbaba_odBoxOk 5
      ⟨1687, 1688, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_43 :
    b6as_00bbaba_odBoxOk 5
      ⟨1688, 1689, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_44 :
    b6as_00bbaba_odBoxOk 5
      ⟨1689, 1691, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_45 :
    b6as_00bbaba_odBoxOk 5
      ⟨1691, 1693, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_46 :
    b6as_00bbaba_odBoxOk 5
      ⟨1693, 1695, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_47 :
    b6as_00bbaba_odBoxOk 5
      ⟨1695, 1697, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_48 :
    b6as_00bbaba_odBoxOk 5
      ⟨1697, 1699, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_49 :
    b6as_00bbaba_odBoxOk 5
      ⟨1699, 1701, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_50 :
    b6as_00bbaba_odBoxOk 5
      ⟨1701, 1703, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_51 :
    b6as_00bbaba_odBoxOk 5
      ⟨1703, 1705, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_52 :
    b6as_00bbaba_odBoxOk 5
      ⟨1705, 1707, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_53 :
    b6as_00bbaba_odBoxOk 5
      ⟨1707, 1709, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_54 :
    b6as_00bbaba_odBoxOk 5
      ⟨1709, 1711, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_55 :
    b6as_00bbaba_odBoxOk 5
      ⟨1711, 1713, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_56 :
    b6as_00bbaba_odBoxOk 5
      ⟨1713, 1715, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_57 :
    b6as_00bbaba_odBoxOk 5
      ⟨1715, 1717, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_58 :
    b6as_00bbaba_odBoxOk 5
      ⟨1717, 1719, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_59 :
    b6as_00bbaba_odBoxOk 5
      ⟨1719, 1721, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_60 :
    b6as_00bbaba_odBoxOk 5
      ⟨1721, 1723, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_61 :
    b6as_00bbaba_odBoxOk 5
      ⟨1723, 1725, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_62 :
    b6as_00bbaba_odBoxOk 5
      ⟨1725, 1727, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_63 :
    b6as_00bbaba_odBoxOk 5
      ⟨1727, 1729, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_64 :
    b6as_00bbaba_odBoxOk 5
      ⟨1729, 1731, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_65 :
    b6as_00bbaba_odBoxOk 5
      ⟨1731, 1733, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_66 :
    b6as_00bbaba_odBoxOk 5
      ⟨1733, 1735, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_67 :
    b6as_00bbaba_odBoxOk 5
      ⟨1735, 1737, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_68 :
    b6as_00bbaba_odBoxOk 5
      ⟨1737, 1739, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_69 :
    b6as_00bbaba_odBoxOk 5
      ⟨1739, 1741, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_70 :
    b6as_00bbaba_odBoxOk 5
      ⟨1741, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_71 :
    b6as_00bbaba_odBoxOk 5
      ⟨1743, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_72 :
    b6as_00bbaba_odBoxOk 5
      ⟨1745, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_73 :
    b6as_00bbaba_odBoxOk 5
      ⟨1747, 1749, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_74 :
    b6as_00bbaba_odBoxOk 5
      ⟨1749, 1751, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_75 :
    b6as_00bbaba_odBoxOk 5
      ⟨1751, 1753, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_76 :
    b6as_00bbaba_odBoxOk 5
      ⟨1753, 1755, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_77 :
    b6as_00bbaba_odBoxOk 5
      ⟨1755, 1757, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_78 :
    b6as_00bbaba_odBoxOk 5
      ⟨1757, 1759, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_79 :
    b6as_00bbaba_odBoxOk 5
      ⟨1759, 1760, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_80 :
    b6as_00bbaba_odBoxOk 5
      ⟨1760, 1761, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_81 :
    b6as_00bbaba_odBoxOk 5
      ⟨1761, 1762, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_82 :
    b6as_00bbaba_odBoxOk 5
      ⟨1762, 1763, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_83 :
    b6as_00bbaba_odBoxOk 5
      ⟨1763, 1764, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_84 :
    b6as_00bbaba_odBoxOk 5
      ⟨1764, 1765, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_85 :
    b6as_00bbaba_odBoxOk 5
      ⟨1765, 1766, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_86 :
    b6as_00bbaba_odBoxOk 5
      ⟨1766, 1767, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_87 :
    b6as_00bbaba_odBoxOk 5
      ⟨1767, 1768, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_88 :
    b6as_00bbaba_odBoxOk 5
      ⟨1768, 1769, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_89 :
    b6as_00bbaba_odBoxOk 5
      ⟨1769, 1770, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_90 :
    b6as_00bbaba_odBoxOk 5
      ⟨1770, 1771, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_91 :
    b6as_00bbaba_odBoxOk 5
      ⟨1771, 1772, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_92 :
    b6as_00bbaba_odBoxOk 5
      ⟨1772, 1773, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_93 :
    b6as_00bbaba_odBoxOk 5
      ⟨1773, 1774, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_94 :
    b6as_00bbaba_odBoxOk 5
      ⟨887, 888, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_95 :
    b6as_00bbaba_odBoxOk 5
      ⟨888, 889, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_96 :
    b6as_00bbaba_odBoxOk 5
      ⟨889, 890, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_97 :
    b6as_00bbaba_odBoxOk 5
      ⟨890, 891, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_98 :
    b6as_00bbaba_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_99 :
    b6as_00bbaba_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_100 :
    b6as_00bbaba_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_101 :
    b6as_00bbaba_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_102 :
    b6as_00bbaba_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_103 :
    b6as_00bbaba_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_104 :
    b6as_00bbaba_odBoxOk 5
      ⟨897, 899, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_105 :
    b6as_00bbaba_odBoxOk 5
      ⟨899, 901, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_106 :
    b6as_00bbaba_odBoxOk 5
      ⟨901, 903, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_107 :
    b6as_00bbaba_odBoxOk 5
      ⟨903, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_108 :
    b6as_00bbaba_odBoxOk 5
      ⟨905, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_109 :
    b6as_00bbaba_odBoxOk 5
      ⟨907, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_110 :
    b6as_00bbaba_odBoxOk 5
      ⟨909, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_111 :
    b6as_00bbaba_odBoxOk 5
      ⟨911, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_112 :
    b6as_00bbaba_odBoxOk 5
      ⟨913, 915, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_113 :
    b6as_00bbaba_odBoxOk 5
      ⟨915, 919, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_114 :
    b6as_00bbaba_odBoxOk 5
      ⟨919, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_115 :
    b6as_00bbaba_odBoxOk 5
      ⟨923, 927, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_116 :
    b6as_00bbaba_odBoxOk 5
      ⟨927, 931, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_117 :
    b6as_00bbaba_odBoxOk 5
      ⟨931, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_118 :
    b6as_00bbaba_odBoxOk 5
      ⟨935, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_119 :
    b6as_00bbaba_odBoxOk 5
      ⟨939, 943, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_120 :
    b6as_00bbaba_odBoxOk 5
      ⟨943, 947, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_121 :
    b6as_00bbaba_odBoxOk 5
      ⟨947, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_122 :
    b6as_00bbaba_odBoxOk 5
      ⟨951, 959, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_123 :
    b6as_00bbaba_odBoxOk 5
      ⟨959, 967, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_124 :
    b6as_00bbaba_odBoxOk 5
      ⟨967, 975, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_125 :
    b6as_00bbaba_odBoxOk 5
      ⟨975, 983, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_126 :
    b6as_00bbaba_odBoxOk 5
      ⟨983, 991, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_127 :
    b6as_00bbaba_odBoxOk 5
      ⟨991, 999, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_128 :
    b6as_00bbaba_odBoxOk 5
      ⟨999, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_129 :
    b6as_00bbaba_odBoxOk 5
      ⟨1007, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_130 :
    b6as_00bbaba_odBoxOk 5
      ⟨1015, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_131 :
    b6as_00bbaba_odBoxOk 5
      ⟨1023, 1039, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_132 :
    b6as_00bbaba_odBoxOk 5
      ⟨1039, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_133 :
    b6as_00bbaba_odBoxOk 5
      ⟨1055, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_134 :
    b6as_00bbaba_odBoxOk 5
      ⟨1071, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_135 :
    b6as_00bbaba_odBoxOk 5
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_136 :
    b6as_00bbaba_odBoxOk 5
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_137 :
    b6as_00bbaba_odBoxOk 5
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_138 :
    b6as_00bbaba_odBoxOk 5
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_139 :
    b6as_00bbaba_odBoxOk 5
      ⟨1151, 1167, 128, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_140 :
    b6as_00bbaba_odBoxOk 5
      ⟨1167, 1183, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_141 :
    b6as_00bbaba_odBoxOk 5
      ⟨1183, 1199, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_142 :
    b6as_00bbaba_odBoxOk 5
      ⟨1199, 1231, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_143 :
    b6as_00bbaba_odBoxOk 5
      ⟨1231, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_144 :
    b6as_00bbaba_odBoxOk 5
      ⟨1263, 1295, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_145 :
    b6as_00bbaba_odBoxOk 5
      ⟨1295, 1327, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_146 :
    b6as_00bbaba_odBoxOk 5
      ⟨1327, 1359, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_147 :
    b6as_00bbaba_odBoxOk 5
      ⟨1359, 1391, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_148 :
    b6as_00bbaba_odBoxOk 5
      ⟨1391, 1423, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_149 :
    b6as_00bbaba_odBoxOk 5
      ⟨1423, 1455, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_150 :
    b6as_00bbaba_odBoxOk 5
      ⟨1455, 1487, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_151 :
    b6as_00bbaba_odBoxOk 5
      ⟨1487, 1519, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_152 :
    b6as_00bbaba_odBoxOk 5
      ⟨1519, 1551, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_153 :
    b6as_00bbaba_odBoxOk 5
      ⟨1551, 1583, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_154 :
    b6as_00bbaba_odBoxOk 5
      ⟨1583, 1615, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_155 :
    b6as_00bbaba_odBoxOk 5
      ⟨1615, 1647, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_156 :
    b6as_00bbaba_odBoxOk 5
      ⟨1647, 1679, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_157 :
    b6as_00bbaba_odBoxOk 5
      ⟨1679, 1743, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_158 :
    b6as_00bbaba_odBoxOk 5
      ⟨1743, 1807, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_159 :
    b6as_00bbaba_odBoxOk 5
      ⟨1807, 1871, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_160 :
    b6as_00bbaba_odBoxOk 5
      ⟨1871, 1935, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_161 :
    b6as_00bbaba_odBoxOk 5
      ⟨1935, 1999, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_162 :
    b6as_00bbaba_odBoxOk 5
      ⟨1999, 2063, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_163 :
    b6as_00bbaba_odBoxOk 5
      ⟨2063, 2127, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_164 :
    b6as_00bbaba_odBoxOk 5
      ⟨2127, 2191, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_165 :
    b6as_00bbaba_odBoxOk 5
      ⟨2191, 2255, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_166 :
    b6as_00bbaba_odBoxOk 5
      ⟨2255, 2319, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_167 :
    b6as_00bbaba_odBoxOk 5
      ⟨2319, 2383, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_168 :
    b6as_00bbaba_odBoxOk 5
      ⟨2383, 2447, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_169 :
    b6as_00bbaba_odBoxOk 5
      ⟨2447, 2511, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_170 :
    b6as_00bbaba_odBoxOk 5
      ⟨2511, 2575, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_171 :
    b6as_00bbaba_odBoxOk 5
      ⟨2575, 2639, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_172 :
    b6as_00bbaba_odBoxOk 5
      ⟨2639, 2703, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_173 :
    b6as_00bbaba_odBoxOk 5
      ⟨2703, 2831, 128, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_174 :
    b6as_00bbaba_odBoxOk 5
      ⟨2831, 2959, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_175 :
    b6as_00bbaba_odBoxOk 5
      ⟨2959, 3087, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_176 :
    b6as_00bbaba_odBoxOk 5
      ⟨3087, 3215, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_177 :
    b6as_00bbaba_odBoxOk 5
      ⟨3215, 3343, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_178 :
    b6as_00bbaba_odBoxOk 5
      ⟨3343, 3471, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_179 :
    b6as_00bbaba_odBoxOk 5
      ⟨3471, 3599, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_180 :
    b6as_00bbaba_odBoxOk 5
      ⟨3599, 3727, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_181 :
    b6as_00bbaba_odBoxOk 5
      ⟨3727, 3855, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_182 :
    b6as_00bbaba_odBoxOk 5
      ⟨3855, 3983, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_183 :
    b6as_00bbaba_odBoxOk 5
      ⟨3983, 4111, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_184 :
    b6as_00bbaba_odBoxOk 5
      ⟨4111, 4239, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_185 :
    b6as_00bbaba_odBoxOk 5
      ⟨4239, 4367, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_186 :
    b6as_00bbaba_odBoxOk 5
      ⟨4367, 4495, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_187 :
    b6as_00bbaba_odBoxOk 5
      ⟨4495, 4751, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_188 :
    b6as_00bbaba_odBoxOk 5
      ⟨4751, 5007, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_189 :
    b6as_00bbaba_odBoxOk 5
      ⟨5007, 5263, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_190 :
    b6as_00bbaba_odBoxOk 5
      ⟨5263, 5519, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_191 :
    b6as_00bbaba_odBoxOk 5
      ⟨5519, 5775, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_192 :
    b6as_00bbaba_odBoxOk 5
      ⟨11550, 11919, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_193 :
    b6as_00bbaba_odBoxOk 5
      ⟨11919, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 5
      48 1
      1721 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 5
      48 1
      6 1 (b6as_00bbaba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_59 <|
  hr
private theorem b6as_00bbaba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 5
      48 1
      943 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 5
      48 1
      1721 256 (b6as_00bbaba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_119 <|
  hr
private theorem b6as_00bbaba_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 5
      48 1
      3599 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 5
      48 1
      943 128 (b6as_00bbaba_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_179 <|
  hr
private theorem b6as_00bbaba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 5
      48 1
      3599 128 b6as_00bbaba_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od5_193 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6as_00bbaba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 5
      48 1
      6 1 b6as_00bbaba_od5_boxes = true :=
  b6as_00bbaba_od5_ok_s0 <|
  b6as_00bbaba_od5_ok_s1 <|
  b6as_00bbaba_od5_ok_s2 <|
  b6as_00bbaba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
