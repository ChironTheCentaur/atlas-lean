/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bbaCore

/-!
# Mixed Odd Chunk 4 for `[0.518225,0.5184]x[1.3955,1.39575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6s2t7_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00bba_od4_0 :
    b6s2t7_00bba_odBoxOk 4
      ⟨320, 321, 64, 43, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_1 :
    b6s2t7_00bba_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_2 :
    b6s2t7_00bba_odBoxOk 4
      ⟨323, 327, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_3 :
    b6s2t7_00bba_odBoxOk 4
      ⟨327, 331, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_4 :
    b6s2t7_00bba_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_5 :
    b6s2t7_00bba_odBoxOk 4
      ⟨339, 347, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_6 :
    b6s2t7_00bba_odBoxOk 4
      ⟨347, 355, 64, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_7 :
    b6s2t7_00bba_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_8 :
    b6s2t7_00bba_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_9 :
    b6s2t7_00bba_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_10 :
    b6s2t7_00bba_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_11 :
    b6s2t7_00bba_odBoxOk 4
      ⟨371, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_12 :
    b6s2t7_00bba_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_13 :
    b6s2t7_00bba_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_14 :
    b6s2t7_00bba_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_15 :
    b6s2t7_00bba_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_16 :
    b6s2t7_00bba_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_17 :
    b6s2t7_00bba_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_18 :
    b6s2t7_00bba_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_19 :
    b6s2t7_00bba_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_20 :
    b6s2t7_00bba_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_21 :
    b6s2t7_00bba_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_22 :
    b6s2t7_00bba_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_23 :
    b6s2t7_00bba_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_24 :
    b6s2t7_00bba_odBoxOk 4
      ⟨783, 784, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_25 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_26 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1569, 1570, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_27 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_28 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1571, 1573, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_29 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1573, 1575, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_30 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1575, 1577, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_31 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1577, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_32 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1579, 1583, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_33 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1583, 1587, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_34 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1587, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_35 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1591, 1599, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_36 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1599, 1607, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_37 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1607, 1615, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_38 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1615, 1623, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_39 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1623, 1631, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_40 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1631, 1647, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_41 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1647, 1663, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_42 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1663, 1679, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_43 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1679, 1695, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_44 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1695, 1711, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_45 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1711, 1727, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_46 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1727, 1743, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_47 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1743, 1759, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_48 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1759, 1791, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_49 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1791, 1823, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_50 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1823, 1855, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_51 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1855, 1887, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_52 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1887, 1919, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_53 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1919, 1951, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_54 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1951, 1983, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_55 :
    b6s2t7_00bba_odBoxOk 4
      ⟨1983, 2015, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_56 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2015, 2047, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_57 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2047, 2079, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_58 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2079, 2111, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_59 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2111, 2143, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_60 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2143, 2175, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_61 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2175, 2207, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_62 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2207, 2239, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_63 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2239, 2271, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_64 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2271, 2303, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_65 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2303, 2335, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_66 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2335, 2367, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_67 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2367, 2399, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_68 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2399, 2431, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_69 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2431, 2463, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_70 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2463, 2495, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_71 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2495, 2527, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_72 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2527, 2559, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_73 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2559, 2591, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_74 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2591, 2607, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_75 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2607, 2623, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_76 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2623, 2639, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_77 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2639, 2655, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_78 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2655, 2671, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_79 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2671, 2687, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_80 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2687, 2703, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_81 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2703, 2719, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_82 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2719, 2735, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_83 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2735, 2751, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_84 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2751, 2767, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_85 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2767, 2783, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_86 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2783, 2791, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_87 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2791, 2799, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_88 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2799, 2807, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_89 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2807, 2815, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_90 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2815, 2823, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_91 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2823, 2831, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_92 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2831, 2839, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_93 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2839, 2847, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_94 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2847, 2863, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_95 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2863, 2879, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_96 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2879, 2895, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_97 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2895, 2911, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_98 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2911, 2927, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_99 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2927, 2943, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_100 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2943, 2959, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_101 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2959, 2975, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_102 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2975, 2991, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_103 :
    b6s2t7_00bba_odBoxOk 4
      ⟨2991, 3007, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_104 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3007, 3039, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_105 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3039, 3071, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_106 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3071, 3103, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_107 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3103, 3135, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_108 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3135, 3167, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_109 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3167, 3199, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_110 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3199, 3231, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_111 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3231, 3263, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_112 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3263, 3295, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_113 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3295, 3327, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_114 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3327, 3391, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_115 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3391, 3455, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_116 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3455, 3519, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_117 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3519, 3583, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_118 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3583, 3647, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_119 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3647, 3711, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_120 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3711, 3775, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_121 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3775, 3839, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_122 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3839, 3903, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_123 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3903, 3967, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_124 :
    b6s2t7_00bba_odBoxOk 4
      ⟨3967, 4031, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_125 :
    b6s2t7_00bba_odBoxOk 4
      ⟨4031, 4095, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_126 :
    b6s2t7_00bba_odBoxOk 4
      ⟨4095, 4223, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_127 :
    b6s2t7_00bba_odBoxOk 4
      ⟨4223, 4351, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_128 :
    b6s2t7_00bba_odBoxOk 4
      ⟨4351, 4479, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_129 :
    b6s2t7_00bba_odBoxOk 4
      ⟨4479, 4607, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_130 :
    b6s2t7_00bba_odBoxOk 4
      ⟨4607, 4735, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_131 :
    b6s2t7_00bba_odBoxOk 4
      ⟨4735, 4863, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_132 :
    b6s2t7_00bba_odBoxOk 4
      ⟨4863, 4991, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_133 :
    b6s2t7_00bba_odBoxOk 4
      ⟨4991, 5119, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_134 :
    b6s2t7_00bba_odBoxOk 4
      ⟨5119, 5247, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_135 :
    b6s2t7_00bba_odBoxOk 4
      ⟨5247, 5375, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_136 :
    b6s2t7_00bba_odBoxOk 4
      ⟨5375, 5503, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_137 :
    b6s2t7_00bba_odBoxOk 4
      ⟨5503, 5631, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_138 :
    b6s2t7_00bba_odBoxOk 4
      ⟨5631, 5759, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_139 :
    b6s2t7_00bba_odBoxOk 4
      ⟨5759, 5887, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_140 :
    b6s2t7_00bba_odBoxOk 4
      ⟨5887, 6143, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_141 :
    b6s2t7_00bba_odBoxOk 4
      ⟨6143, 6399, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_142 :
    b6s2t7_00bba_odBoxOk 4
      ⟨6399, 6655, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_143 :
    b6s2t7_00bba_odBoxOk 4
      ⟨6655, 6911, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_144 :
    b6s2t7_00bba_odBoxOk 4
      ⟨6911, 7167, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_145 :
    b6s2t7_00bba_odBoxOk 4
      ⟨7167, 7423, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_146 :
    b6s2t7_00bba_odBoxOk 4
      ⟨7423, 7679, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_147 :
    b6s2t7_00bba_odBoxOk 4
      ⟨7679, 7935, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_148 :
    b6s2t7_00bba_odBoxOk 4
      ⟨7935, 8191, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_149 :
    b6s2t7_00bba_odBoxOk 4
      ⟨8191, 8447, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_150 :
    b6s2t7_00bba_odBoxOk 4
      ⟨8447, 8703, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_151 :
    b6s2t7_00bba_odBoxOk 4
      ⟨8703, 8959, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_152 :
    b6s2t7_00bba_odBoxOk 4
      ⟨8959, 9215, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_153 :
    b6s2t7_00bba_odBoxOk 4
      ⟨9215, 9471, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_154 :
    b6s2t7_00bba_odBoxOk 4
      ⟨9471, 9983, 256, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_155 :
    b6s2t7_00bba_odBoxOk 4
      ⟨9983, 10495, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_156 :
    b6s2t7_00bba_odBoxOk 4
      ⟨10495, 11007, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_157 :
    b6s2t7_00bba_odBoxOk 4
      ⟨11007, 11519, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_158 :
    b6s2t7_00bba_odBoxOk 4
      ⟨23038, 23807, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_159 :
    b6s2t7_00bba_odBoxOk 4
      ⟨23807, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 4
      48 1
      2143 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 4
      48 1
      5 1 (b6s2t7_00bba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_59 <|
  hr
private theorem b6s2t7_00bba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 4
      48 1
      3711 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 4
      48 1
      2143 256 (b6s2t7_00bba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_119 <|
  hr
private theorem b6s2t7_00bba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 4
      48 1
      3711 256 b6s2t7_00bba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od4_159 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2t7_00bba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 4
      48 1
      5 1 b6s2t7_00bba_od4_boxes = true :=
  b6s2t7_00bba_od4_ok_s0 <|
  b6s2t7_00bba_od4_ok_s1 <|
  b6s2t7_00bba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
