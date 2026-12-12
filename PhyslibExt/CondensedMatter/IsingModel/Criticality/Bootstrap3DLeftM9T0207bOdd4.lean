/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0207bCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.3875,1.388]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t02_07b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_07b_od4_0 :
    m9t02_07b_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_1 :
    m9t02_07b_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_2 :
    m9t02_07b_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_3 :
    m9t02_07b_odBoxOk 4
      ⟨165, 169, 32, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_4 :
    m9t02_07b_odBoxOk 4
      ⟨169, 173, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_5 :
    m9t02_07b_odBoxOk 4
      ⟨173, 177, 32, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_6 :
    m9t02_07b_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_7 :
    m9t02_07b_odBoxOk 4
      ⟨179, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_8 :
    m9t02_07b_odBoxOk 4
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_9 :
    m9t02_07b_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_10 :
    m9t02_07b_odBoxOk 4
      ⟨185, 187, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_11 :
    m9t02_07b_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_12 :
    m9t02_07b_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_13 :
    m9t02_07b_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_14 :
    m9t02_07b_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_15 :
    m9t02_07b_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_16 :
    m9t02_07b_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_17 :
    m9t02_07b_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_18 :
    m9t02_07b_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_19 :
    m9t02_07b_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_20 :
    m9t02_07b_odBoxOk 4
      ⟨389, 390, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_21 :
    m9t02_07b_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_22 :
    m9t02_07b_odBoxOk 4
      ⟨781, 782, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_23 :
    m9t02_07b_odBoxOk 4
      ⟨782, 783, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_24 :
    m9t02_07b_odBoxOk 4
      ⟨1566, 1567, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_25 :
    m9t02_07b_odBoxOk 4
      ⟨1567, 1569, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_26 :
    m9t02_07b_odBoxOk 4
      ⟨1569, 1571, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_27 :
    m9t02_07b_odBoxOk 4
      ⟨1571, 1573, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_28 :
    m9t02_07b_odBoxOk 4
      ⟨1573, 1575, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_29 :
    m9t02_07b_odBoxOk 4
      ⟨1575, 1579, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_30 :
    m9t02_07b_odBoxOk 4
      ⟨1579, 1583, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_31 :
    m9t02_07b_odBoxOk 4
      ⟨1583, 1587, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_32 :
    m9t02_07b_odBoxOk 4
      ⟨1587, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_33 :
    m9t02_07b_odBoxOk 4
      ⟨1591, 1599, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_34 :
    m9t02_07b_odBoxOk 4
      ⟨1599, 1607, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_35 :
    m9t02_07b_odBoxOk 4
      ⟨1607, 1615, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_36 :
    m9t02_07b_odBoxOk 4
      ⟨1615, 1623, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_37 :
    m9t02_07b_odBoxOk 4
      ⟨1623, 1631, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_38 :
    m9t02_07b_odBoxOk 4
      ⟨1631, 1647, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_39 :
    m9t02_07b_odBoxOk 4
      ⟨1647, 1663, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_40 :
    m9t02_07b_odBoxOk 4
      ⟨1663, 1679, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_41 :
    m9t02_07b_odBoxOk 4
      ⟨1679, 1695, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_42 :
    m9t02_07b_odBoxOk 4
      ⟨1695, 1711, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_43 :
    m9t02_07b_odBoxOk 4
      ⟨1711, 1727, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_44 :
    m9t02_07b_odBoxOk 4
      ⟨1727, 1743, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_45 :
    m9t02_07b_odBoxOk 4
      ⟨1743, 1759, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_46 :
    m9t02_07b_odBoxOk 4
      ⟨1759, 1791, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_47 :
    m9t02_07b_odBoxOk 4
      ⟨1791, 1823, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_48 :
    m9t02_07b_odBoxOk 4
      ⟨1823, 1855, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_49 :
    m9t02_07b_odBoxOk 4
      ⟨1855, 1887, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_50 :
    m9t02_07b_odBoxOk 4
      ⟨1887, 1919, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_51 :
    m9t02_07b_odBoxOk 4
      ⟨1919, 1951, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_52 :
    m9t02_07b_odBoxOk 4
      ⟨1951, 1983, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_53 :
    m9t02_07b_odBoxOk 4
      ⟨1983, 2015, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_54 :
    m9t02_07b_odBoxOk 4
      ⟨2015, 2047, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_55 :
    m9t02_07b_odBoxOk 4
      ⟨2047, 2079, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_56 :
    m9t02_07b_odBoxOk 4
      ⟨2079, 2111, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_57 :
    m9t02_07b_odBoxOk 4
      ⟨2111, 2143, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_58 :
    m9t02_07b_odBoxOk 4
      ⟨2143, 2175, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_59 :
    m9t02_07b_odBoxOk 4
      ⟨2175, 2207, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_60 :
    m9t02_07b_odBoxOk 4
      ⟨2207, 2239, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_61 :
    m9t02_07b_odBoxOk 4
      ⟨2239, 2271, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_62 :
    m9t02_07b_odBoxOk 4
      ⟨2271, 2303, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_63 :
    m9t02_07b_odBoxOk 4
      ⟨2303, 2335, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_64 :
    m9t02_07b_odBoxOk 4
      ⟨2335, 2367, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_65 :
    m9t02_07b_odBoxOk 4
      ⟨2367, 2399, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_66 :
    m9t02_07b_odBoxOk 4
      ⟨2399, 2431, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_67 :
    m9t02_07b_odBoxOk 4
      ⟨2431, 2463, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_68 :
    m9t02_07b_odBoxOk 4
      ⟨2463, 2495, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_69 :
    m9t02_07b_odBoxOk 4
      ⟨2495, 2527, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_70 :
    m9t02_07b_odBoxOk 4
      ⟨2527, 2559, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_71 :
    m9t02_07b_odBoxOk 4
      ⟨2559, 2591, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_72 :
    m9t02_07b_odBoxOk 4
      ⟨2591, 2607, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_73 :
    m9t02_07b_odBoxOk 4
      ⟨2607, 2623, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_74 :
    m9t02_07b_odBoxOk 4
      ⟨2623, 2639, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_75 :
    m9t02_07b_odBoxOk 4
      ⟨2639, 2655, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_76 :
    m9t02_07b_odBoxOk 4
      ⟨2655, 2671, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_77 :
    m9t02_07b_odBoxOk 4
      ⟨2671, 2687, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_78 :
    m9t02_07b_odBoxOk 4
      ⟨2687, 2703, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_79 :
    m9t02_07b_odBoxOk 4
      ⟨2703, 2719, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_80 :
    m9t02_07b_odBoxOk 4
      ⟨2719, 2735, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_81 :
    m9t02_07b_odBoxOk 4
      ⟨2735, 2751, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_82 :
    m9t02_07b_odBoxOk 4
      ⟨2751, 2767, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_83 :
    m9t02_07b_odBoxOk 4
      ⟨2767, 2783, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_84 :
    m9t02_07b_odBoxOk 4
      ⟨2783, 2799, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_85 :
    m9t02_07b_odBoxOk 4
      ⟨2799, 2815, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_86 :
    m9t02_07b_odBoxOk 4
      ⟨2815, 2831, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_87 :
    m9t02_07b_odBoxOk 4
      ⟨2831, 2847, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_88 :
    m9t02_07b_odBoxOk 4
      ⟨2847, 2863, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_89 :
    m9t02_07b_odBoxOk 4
      ⟨2863, 2879, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_90 :
    m9t02_07b_odBoxOk 4
      ⟨2879, 2895, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_91 :
    m9t02_07b_odBoxOk 4
      ⟨2895, 2911, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_92 :
    m9t02_07b_odBoxOk 4
      ⟨2911, 2927, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_93 :
    m9t02_07b_odBoxOk 4
      ⟨2927, 2943, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_94 :
    m9t02_07b_odBoxOk 4
      ⟨2943, 2959, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_95 :
    m9t02_07b_odBoxOk 4
      ⟨2959, 2991, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_96 :
    m9t02_07b_odBoxOk 4
      ⟨2991, 3023, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_97 :
    m9t02_07b_odBoxOk 4
      ⟨3023, 3055, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_98 :
    m9t02_07b_odBoxOk 4
      ⟨3055, 3087, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_99 :
    m9t02_07b_odBoxOk 4
      ⟨3087, 3119, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_100 :
    m9t02_07b_odBoxOk 4
      ⟨3119, 3151, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_101 :
    m9t02_07b_odBoxOk 4
      ⟨3151, 3183, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_102 :
    m9t02_07b_odBoxOk 4
      ⟨3183, 3215, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_103 :
    m9t02_07b_odBoxOk 4
      ⟨3215, 3247, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_104 :
    m9t02_07b_odBoxOk 4
      ⟨3247, 3279, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_105 :
    m9t02_07b_odBoxOk 4
      ⟨3279, 3343, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_106 :
    m9t02_07b_odBoxOk 4
      ⟨3343, 3407, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_107 :
    m9t02_07b_odBoxOk 4
      ⟨3407, 3471, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_108 :
    m9t02_07b_odBoxOk 4
      ⟨3471, 3535, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_109 :
    m9t02_07b_odBoxOk 4
      ⟨3535, 3599, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_110 :
    m9t02_07b_odBoxOk 4
      ⟨3599, 3663, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_111 :
    m9t02_07b_odBoxOk 4
      ⟨3663, 3727, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_112 :
    m9t02_07b_odBoxOk 4
      ⟨3727, 3791, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_113 :
    m9t02_07b_odBoxOk 4
      ⟨3791, 3855, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_114 :
    m9t02_07b_odBoxOk 4
      ⟨3855, 3919, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_115 :
    m9t02_07b_odBoxOk 4
      ⟨3919, 3983, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_116 :
    m9t02_07b_odBoxOk 4
      ⟨3983, 4047, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_117 :
    m9t02_07b_odBoxOk 4
      ⟨4047, 4175, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_118 :
    m9t02_07b_odBoxOk 4
      ⟨4175, 4303, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_119 :
    m9t02_07b_odBoxOk 4
      ⟨4303, 4431, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_120 :
    m9t02_07b_odBoxOk 4
      ⟨4431, 4559, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_121 :
    m9t02_07b_odBoxOk 4
      ⟨4559, 4687, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_122 :
    m9t02_07b_odBoxOk 4
      ⟨4687, 4815, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_123 :
    m9t02_07b_odBoxOk 4
      ⟨4815, 4943, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_124 :
    m9t02_07b_odBoxOk 4
      ⟨4943, 5071, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_125 :
    m9t02_07b_odBoxOk 4
      ⟨5071, 5199, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_126 :
    m9t02_07b_odBoxOk 4
      ⟨5199, 5327, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_127 :
    m9t02_07b_odBoxOk 4
      ⟨5327, 5455, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_128 :
    m9t02_07b_odBoxOk 4
      ⟨5455, 5583, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_129 :
    m9t02_07b_odBoxOk 4
      ⟨5583, 5711, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_130 :
    m9t02_07b_odBoxOk 4
      ⟨5711, 5967, 256, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_131 :
    m9t02_07b_odBoxOk 4
      ⟨5967, 6223, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_132 :
    m9t02_07b_odBoxOk 4
      ⟨6223, 6479, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_133 :
    m9t02_07b_odBoxOk 4
      ⟨6479, 6735, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_134 :
    m9t02_07b_odBoxOk 4
      ⟨6735, 6991, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_135 :
    m9t02_07b_odBoxOk 4
      ⟨6991, 7247, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_136 :
    m9t02_07b_odBoxOk 4
      ⟨7247, 7503, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_137 :
    m9t02_07b_odBoxOk 4
      ⟨7503, 7759, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_138 :
    m9t02_07b_odBoxOk 4
      ⟨7759, 8015, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_139 :
    m9t02_07b_odBoxOk 4
      ⟨8015, 8271, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_140 :
    m9t02_07b_odBoxOk 4
      ⟨8271, 8527, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_141 :
    m9t02_07b_odBoxOk 4
      ⟨8527, 8783, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_142 :
    m9t02_07b_odBoxOk 4
      ⟨8783, 9039, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_143 :
    m9t02_07b_odBoxOk 4
      ⟨9039, 9295, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_144 :
    m9t02_07b_odBoxOk 4
      ⟨9295, 9807, 256, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_145 :
    m9t02_07b_odBoxOk 4
      ⟨9807, 10319, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_146 :
    m9t02_07b_odBoxOk 4
      ⟨10319, 10831, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_147 :
    m9t02_07b_odBoxOk 4
      ⟨10831, 11343, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_148 :
    m9t02_07b_odBoxOk 4
      ⟨22686, 23631, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_149 :
    m9t02_07b_odBoxOk 4
      ⟨23631, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 4
      48 1
      2207 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 4
      48 1
      5 1 (m9t02_07b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_59 <|
  hr
private theorem m9t02_07b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 4
      48 1
      4431 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 4
      48 1
      2207 256 (m9t02_07b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_119 <|
  hr
private theorem m9t02_07b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 4
      48 1
      4431 256 m9t02_07b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_od4_149 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_07b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 4
      48 1
      5 1 m9t02_07b_od4_boxes = true :=
  m9t02_07b_od4_ok_s0 <|
  m9t02_07b_od4_ok_s1 <|
  m9t02_07b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
