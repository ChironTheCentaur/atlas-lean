/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaCore

/-!
# Mixed Odd Chunk 4 for `[0.516875,0.517]x[1.4,1.400125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t09_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbaba_od4_0 :
    m9t09_04bbaba_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_1 :
    m9t09_04bbaba_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_2 :
    m9t09_04bbaba_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_3 :
    m9t09_04bbaba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_4 :
    m9t09_04bbaba_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_5 :
    m9t09_04bbaba_odBoxOk 4
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_6 :
    m9t09_04bbaba_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_7 :
    m9t09_04bbaba_odBoxOk 4
      ⟨90, 91, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_8 :
    m9t09_04bbaba_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_9 :
    m9t09_04bbaba_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_10 :
    m9t09_04bbaba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_11 :
    m9t09_04bbaba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_12 :
    m9t09_04bbaba_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_13 :
    m9t09_04bbaba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_14 :
    m9t09_04bbaba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_15 :
    m9t09_04bbaba_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_16 :
    m9t09_04bbaba_odBoxOk 4
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_17 :
    m9t09_04bbaba_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_18 :
    m9t09_04bbaba_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_19 :
    m9t09_04bbaba_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_20 :
    m9t09_04bbaba_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_21 :
    m9t09_04bbaba_odBoxOk 4
      ⟨386, 387, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_22 :
    m9t09_04bbaba_odBoxOk 4
      ⟨774, 775, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_23 :
    m9t09_04bbaba_odBoxOk 4
      ⟨775, 776, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_24 :
    m9t09_04bbaba_odBoxOk 4
      ⟨776, 777, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_25 :
    m9t09_04bbaba_odBoxOk 4
      ⟨777, 778, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_26 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1556, 1557, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_27 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1557, 1558, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_28 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1558, 1559, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_29 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1559, 1560, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_30 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1560, 1561, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_31 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1561, 1562, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_32 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1562, 1563, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_33 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1563, 1565, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_34 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1565, 1567, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_35 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1567, 1569, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_36 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1569, 1571, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_37 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1571, 1575, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_38 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1575, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_39 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1579, 1583, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_40 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1583, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_41 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1587, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_42 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1591, 1599, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_43 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1599, 1607, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_44 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1607, 1615, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_45 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1615, 1623, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_46 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1623, 1631, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_47 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1631, 1639, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_48 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1639, 1647, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_49 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1647, 1655, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_50 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1655, 1671, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_51 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1671, 1687, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_52 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1687, 1703, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_53 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1703, 1719, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_54 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1719, 1735, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_55 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1735, 1751, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_56 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1751, 1767, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_57 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1767, 1783, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_58 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1783, 1799, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_59 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1799, 1815, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_60 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1815, 1831, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_61 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1831, 1847, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_62 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1847, 1863, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_63 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1863, 1879, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_64 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1879, 1895, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_65 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1895, 1911, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_66 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1911, 1927, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_67 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1927, 1943, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_68 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1943, 1959, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_69 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1959, 1975, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_70 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1975, 1991, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_71 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1991, 2007, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_72 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2007, 2023, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_73 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2023, 2039, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_74 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2039, 2055, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_75 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2055, 2071, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_76 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2071, 2087, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_77 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2087, 2103, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_78 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2103, 2119, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_79 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2119, 2135, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_80 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2135, 2151, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_81 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2151, 2167, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_82 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2167, 2183, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_83 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2183, 2199, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_84 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2199, 2215, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_85 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2215, 2231, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_86 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2231, 2247, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_87 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2247, 2263, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_88 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2263, 2279, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_89 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2279, 2295, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_90 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2295, 2311, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_91 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2311, 2327, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_92 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2327, 2343, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_93 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2343, 2359, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_94 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2359, 2375, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_95 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2375, 2391, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_96 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2391, 2407, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_97 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2407, 2423, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_98 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2423, 2431, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_99 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2431, 2439, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_100 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2439, 2447, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_101 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2447, 2455, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_102 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2455, 2463, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_103 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2463, 2471, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_104 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2471, 2479, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_105 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2479, 2487, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_106 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2487, 2495, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_107 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2495, 2503, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_108 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2503, 2511, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_109 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2511, 2519, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_110 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2519, 2527, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_111 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2527, 2543, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_112 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2543, 2559, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_113 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2559, 2575, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_114 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2575, 2591, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_115 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2591, 2607, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_116 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2607, 2623, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_117 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2623, 2639, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_118 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2639, 2655, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_119 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2655, 2671, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_120 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2671, 2687, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_121 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2687, 2703, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_122 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2703, 2719, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_123 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2719, 2735, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_124 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2735, 2767, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_125 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2767, 2799, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_126 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2799, 2831, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_127 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2831, 2863, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_128 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2863, 2895, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_129 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2895, 2927, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_130 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2927, 2959, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_131 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2959, 2991, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_132 :
    m9t09_04bbaba_odBoxOk 4
      ⟨2991, 3023, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_133 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3023, 3055, 256, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_134 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3055, 3087, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_135 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3087, 3119, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_136 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3119, 3151, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_137 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3151, 3215, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_138 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3215, 3279, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_139 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3279, 3343, 256, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_140 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3343, 3407, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_141 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3407, 3471, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_142 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3471, 3535, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_143 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3535, 3599, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_144 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3599, 3663, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_145 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3663, 3727, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_146 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3727, 3791, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_147 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3791, 3855, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_148 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3855, 3919, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_149 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3919, 3983, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_150 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3983, 4047, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_151 :
    m9t09_04bbaba_odBoxOk 4
      ⟨4047, 4175, 256, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_152 :
    m9t09_04bbaba_odBoxOk 4
      ⟨4175, 4303, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_153 :
    m9t09_04bbaba_odBoxOk 4
      ⟨4303, 4431, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_154 :
    m9t09_04bbaba_odBoxOk 4
      ⟨4431, 4559, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_155 :
    m9t09_04bbaba_odBoxOk 4
      ⟨4559, 4687, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_156 :
    m9t09_04bbaba_odBoxOk 4
      ⟨4687, 4815, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_157 :
    m9t09_04bbaba_odBoxOk 4
      ⟨4815, 4943, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_158 :
    m9t09_04bbaba_odBoxOk 4
      ⟨4943, 5071, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_159 :
    m9t09_04bbaba_odBoxOk 4
      ⟨5071, 5199, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_160 :
    m9t09_04bbaba_odBoxOk 4
      ⟨5199, 5327, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_161 :
    m9t09_04bbaba_odBoxOk 4
      ⟨5327, 5455, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_162 :
    m9t09_04bbaba_odBoxOk 4
      ⟨5455, 5583, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_163 :
    m9t09_04bbaba_odBoxOk 4
      ⟨5583, 5711, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_164 :
    m9t09_04bbaba_odBoxOk 4
      ⟨5711, 5839, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_165 :
    m9t09_04bbaba_odBoxOk 4
      ⟨5839, 6095, 256, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_166 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6095, 6351, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_167 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6351, 6607, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_168 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6607, 6863, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_169 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6863, 7119, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_170 :
    m9t09_04bbaba_odBoxOk 4
      ⟨7119, 7375, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_171 :
    m9t09_04bbaba_odBoxOk 4
      ⟨7375, 7631, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_172 :
    m9t09_04bbaba_odBoxOk 4
      ⟨7631, 7887, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_173 :
    m9t09_04bbaba_odBoxOk 4
      ⟨7887, 8143, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_174 :
    m9t09_04bbaba_odBoxOk 4
      ⟨8143, 8399, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_175 :
    m9t09_04bbaba_odBoxOk 4
      ⟨8399, 8655, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_176 :
    m9t09_04bbaba_odBoxOk 4
      ⟨8655, 8911, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_177 :
    m9t09_04bbaba_odBoxOk 4
      ⟨8911, 9167, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_178 :
    m9t09_04bbaba_odBoxOk 4
      ⟨9167, 9423, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_179 :
    m9t09_04bbaba_odBoxOk 4
      ⟨9423, 9679, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_180 :
    m9t09_04bbaba_odBoxOk 4
      ⟨9679, 10191, 256, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_181 :
    m9t09_04bbaba_odBoxOk 4
      ⟨10191, 10703, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_182 :
    m9t09_04bbaba_odBoxOk 4
      ⟨10703, 11215, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_183 :
    m9t09_04bbaba_odBoxOk 4
      ⟨11215, 11727, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_184 :
    m9t09_04bbaba_odBoxOk 4
      ⟨11727, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 4
      48 1
      1815 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 4
      48 1
      5 1 (m9t09_04bbaba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_59 <|
  hr
private theorem m9t09_04bbaba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 4
      48 1
      2671 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 4
      48 1
      1815 256 (m9t09_04bbaba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_119 <|
  hr
private theorem m9t09_04bbaba_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 4
      48 1
      9679 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 4
      48 1
      2671 256 (m9t09_04bbaba_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_179 <|
  hr
private theorem m9t09_04bbaba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 4
      48 1
      9679 256 m9t09_04bbaba_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od4_184 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04bbaba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 4
      48 1
      5 1 m9t09_04bbaba_od4_boxes = true :=
  m9t09_04bbaba_od4_ok_s0 <|
  m9t09_04bbaba_od4_ok_s1 <|
  m9t09_04bbaba_od4_ok_s2 <|
  m9t09_04bbaba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
