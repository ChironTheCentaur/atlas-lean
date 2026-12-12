/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T04U02Core

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.392,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t04u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04u_02_od4_0 :
    m9t04u_02_odBoxOk 4
      ⟨320, 321, 64, 43, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_1 :
    m9t04u_02_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_2 :
    m9t04u_02_odBoxOk 4
      ⟨323, 327, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_3 :
    m9t04u_02_odBoxOk 4
      ⟨327, 331, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_4 :
    m9t04u_02_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_5 :
    m9t04u_02_odBoxOk 4
      ⟨339, 347, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_6 :
    m9t04u_02_odBoxOk 4
      ⟨347, 355, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_7 :
    m9t04u_02_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_8 :
    m9t04u_02_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_9 :
    m9t04u_02_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_10 :
    m9t04u_02_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_11 :
    m9t04u_02_odBoxOk 4
      ⟨371, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_12 :
    m9t04u_02_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_13 :
    m9t04u_02_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_14 :
    m9t04u_02_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_15 :
    m9t04u_02_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_16 :
    m9t04u_02_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_17 :
    m9t04u_02_odBoxOk 4
      ⟨385, 387, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_18 :
    m9t04u_02_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_19 :
    m9t04u_02_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_20 :
    m9t04u_02_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_21 :
    m9t04u_02_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_22 :
    m9t04u_02_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_23 :
    m9t04u_02_odBoxOk 4
      ⟨782, 783, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_24 :
    m9t04u_02_odBoxOk 4
      ⟨783, 784, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_25 :
    m9t04u_02_odBoxOk 4
      ⟨1568, 1569, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_26 :
    m9t04u_02_odBoxOk 4
      ⟨1569, 1571, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_27 :
    m9t04u_02_odBoxOk 4
      ⟨1571, 1573, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_28 :
    m9t04u_02_odBoxOk 4
      ⟨1573, 1575, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_29 :
    m9t04u_02_odBoxOk 4
      ⟨1575, 1579, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_30 :
    m9t04u_02_odBoxOk 4
      ⟨1579, 1583, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_31 :
    m9t04u_02_odBoxOk 4
      ⟨1583, 1587, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_32 :
    m9t04u_02_odBoxOk 4
      ⟨1587, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_33 :
    m9t04u_02_odBoxOk 4
      ⟨1591, 1599, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_34 :
    m9t04u_02_odBoxOk 4
      ⟨1599, 1607, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_35 :
    m9t04u_02_odBoxOk 4
      ⟨1607, 1615, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_36 :
    m9t04u_02_odBoxOk 4
      ⟨1615, 1623, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_37 :
    m9t04u_02_odBoxOk 4
      ⟨1623, 1639, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_38 :
    m9t04u_02_odBoxOk 4
      ⟨1639, 1655, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_39 :
    m9t04u_02_odBoxOk 4
      ⟨1655, 1671, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_40 :
    m9t04u_02_odBoxOk 4
      ⟨1671, 1687, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_41 :
    m9t04u_02_odBoxOk 4
      ⟨1687, 1703, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_42 :
    m9t04u_02_odBoxOk 4
      ⟨1703, 1719, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_43 :
    m9t04u_02_odBoxOk 4
      ⟨1719, 1735, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_44 :
    m9t04u_02_odBoxOk 4
      ⟨1735, 1751, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_45 :
    m9t04u_02_odBoxOk 4
      ⟨1751, 1783, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_46 :
    m9t04u_02_odBoxOk 4
      ⟨1783, 1815, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_47 :
    m9t04u_02_odBoxOk 4
      ⟨1815, 1847, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_48 :
    m9t04u_02_odBoxOk 4
      ⟨1847, 1879, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_49 :
    m9t04u_02_odBoxOk 4
      ⟨1879, 1911, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_50 :
    m9t04u_02_odBoxOk 4
      ⟨1911, 1943, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_51 :
    m9t04u_02_odBoxOk 4
      ⟨1943, 1975, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_52 :
    m9t04u_02_odBoxOk 4
      ⟨1975, 2007, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_53 :
    m9t04u_02_odBoxOk 4
      ⟨2007, 2039, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_54 :
    m9t04u_02_odBoxOk 4
      ⟨2039, 2071, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_55 :
    m9t04u_02_odBoxOk 4
      ⟨2071, 2103, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_56 :
    m9t04u_02_odBoxOk 4
      ⟨2103, 2135, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_57 :
    m9t04u_02_odBoxOk 4
      ⟨2135, 2167, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_58 :
    m9t04u_02_odBoxOk 4
      ⟨2167, 2199, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_59 :
    m9t04u_02_odBoxOk 4
      ⟨2199, 2231, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_60 :
    m9t04u_02_odBoxOk 4
      ⟨2231, 2263, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_61 :
    m9t04u_02_odBoxOk 4
      ⟨2263, 2295, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_62 :
    m9t04u_02_odBoxOk 4
      ⟨2295, 2327, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_63 :
    m9t04u_02_odBoxOk 4
      ⟨2327, 2359, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_64 :
    m9t04u_02_odBoxOk 4
      ⟨2359, 2391, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_65 :
    m9t04u_02_odBoxOk 4
      ⟨2391, 2423, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_66 :
    m9t04u_02_odBoxOk 4
      ⟨2423, 2455, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_67 :
    m9t04u_02_odBoxOk 4
      ⟨2455, 2487, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_68 :
    m9t04u_02_odBoxOk 4
      ⟨2487, 2519, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_69 :
    m9t04u_02_odBoxOk 4
      ⟨2519, 2551, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_70 :
    m9t04u_02_odBoxOk 4
      ⟨2551, 2583, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_71 :
    m9t04u_02_odBoxOk 4
      ⟨2583, 2615, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_72 :
    m9t04u_02_odBoxOk 4
      ⟨2615, 2647, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_73 :
    m9t04u_02_odBoxOk 4
      ⟨2647, 2663, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_74 :
    m9t04u_02_odBoxOk 4
      ⟨2663, 2679, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_75 :
    m9t04u_02_odBoxOk 4
      ⟨2679, 2695, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_76 :
    m9t04u_02_odBoxOk 4
      ⟨2695, 2711, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_77 :
    m9t04u_02_odBoxOk 4
      ⟨2711, 2727, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_78 :
    m9t04u_02_odBoxOk 4
      ⟨2727, 2743, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_79 :
    m9t04u_02_odBoxOk 4
      ⟨2743, 2759, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_80 :
    m9t04u_02_odBoxOk 4
      ⟨2759, 2775, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_81 :
    m9t04u_02_odBoxOk 4
      ⟨2775, 2791, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_82 :
    m9t04u_02_odBoxOk 4
      ⟨2791, 2807, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_83 :
    m9t04u_02_odBoxOk 4
      ⟨2807, 2823, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_84 :
    m9t04u_02_odBoxOk 4
      ⟨2823, 2839, 256, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_85 :
    m9t04u_02_odBoxOk 4
      ⟨2839, 2847, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_86 :
    m9t04u_02_odBoxOk 4
      ⟨2847, 2855, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_87 :
    m9t04u_02_odBoxOk 4
      ⟨2855, 2863, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_88 :
    m9t04u_02_odBoxOk 4
      ⟨2863, 2871, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_89 :
    m9t04u_02_odBoxOk 4
      ⟨2871, 2879, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_90 :
    m9t04u_02_odBoxOk 4
      ⟨2879, 2895, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_91 :
    m9t04u_02_odBoxOk 4
      ⟨2895, 2911, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_92 :
    m9t04u_02_odBoxOk 4
      ⟨2911, 2927, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_93 :
    m9t04u_02_odBoxOk 4
      ⟨2927, 2943, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_94 :
    m9t04u_02_odBoxOk 4
      ⟨2943, 2959, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_95 :
    m9t04u_02_odBoxOk 4
      ⟨2959, 2975, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_96 :
    m9t04u_02_odBoxOk 4
      ⟨2975, 2991, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_97 :
    m9t04u_02_odBoxOk 4
      ⟨2991, 3007, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_98 :
    m9t04u_02_odBoxOk 4
      ⟨3007, 3023, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_99 :
    m9t04u_02_odBoxOk 4
      ⟨3023, 3039, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_100 :
    m9t04u_02_odBoxOk 4
      ⟨3039, 3071, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_101 :
    m9t04u_02_odBoxOk 4
      ⟨3071, 3103, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_102 :
    m9t04u_02_odBoxOk 4
      ⟨3103, 3135, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_103 :
    m9t04u_02_odBoxOk 4
      ⟨3135, 3167, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_104 :
    m9t04u_02_odBoxOk 4
      ⟨3167, 3199, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_105 :
    m9t04u_02_odBoxOk 4
      ⟨3199, 3231, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_106 :
    m9t04u_02_odBoxOk 4
      ⟨3231, 3263, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_107 :
    m9t04u_02_odBoxOk 4
      ⟨3263, 3295, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_108 :
    m9t04u_02_odBoxOk 4
      ⟨3295, 3327, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_109 :
    m9t04u_02_odBoxOk 4
      ⟨3327, 3359, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_110 :
    m9t04u_02_odBoxOk 4
      ⟨3359, 3423, 256, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_111 :
    m9t04u_02_odBoxOk 4
      ⟨3423, 3487, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_112 :
    m9t04u_02_odBoxOk 4
      ⟨3487, 3551, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_113 :
    m9t04u_02_odBoxOk 4
      ⟨3551, 3615, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_114 :
    m9t04u_02_odBoxOk 4
      ⟨3615, 3679, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_115 :
    m9t04u_02_odBoxOk 4
      ⟨3679, 3743, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_116 :
    m9t04u_02_odBoxOk 4
      ⟨3743, 3807, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_117 :
    m9t04u_02_odBoxOk 4
      ⟨3807, 3871, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_118 :
    m9t04u_02_odBoxOk 4
      ⟨3871, 3935, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_119 :
    m9t04u_02_odBoxOk 4
      ⟨3935, 3999, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_120 :
    m9t04u_02_odBoxOk 4
      ⟨3999, 4063, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_121 :
    m9t04u_02_odBoxOk 4
      ⟨4063, 4127, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_122 :
    m9t04u_02_odBoxOk 4
      ⟨4127, 4191, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_123 :
    m9t04u_02_odBoxOk 4
      ⟨4191, 4319, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_124 :
    m9t04u_02_odBoxOk 4
      ⟨4319, 4447, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_125 :
    m9t04u_02_odBoxOk 4
      ⟨4447, 4575, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_126 :
    m9t04u_02_odBoxOk 4
      ⟨4575, 4703, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_127 :
    m9t04u_02_odBoxOk 4
      ⟨4703, 4831, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_128 :
    m9t04u_02_odBoxOk 4
      ⟨4831, 4959, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_129 :
    m9t04u_02_odBoxOk 4
      ⟨4959, 5087, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_130 :
    m9t04u_02_odBoxOk 4
      ⟨5087, 5215, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_131 :
    m9t04u_02_odBoxOk 4
      ⟨5215, 5343, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_132 :
    m9t04u_02_odBoxOk 4
      ⟨5343, 5471, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_133 :
    m9t04u_02_odBoxOk 4
      ⟨5471, 5599, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_134 :
    m9t04u_02_odBoxOk 4
      ⟨5599, 5727, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_135 :
    m9t04u_02_odBoxOk 4
      ⟨5727, 5855, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_136 :
    m9t04u_02_odBoxOk 4
      ⟨5855, 5983, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_137 :
    m9t04u_02_odBoxOk 4
      ⟨5983, 6239, 256, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_138 :
    m9t04u_02_odBoxOk 4
      ⟨6239, 6495, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_139 :
    m9t04u_02_odBoxOk 4
      ⟨6495, 6751, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_140 :
    m9t04u_02_odBoxOk 4
      ⟨6751, 7007, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_141 :
    m9t04u_02_odBoxOk 4
      ⟨7007, 7263, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_142 :
    m9t04u_02_odBoxOk 4
      ⟨7263, 7519, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_143 :
    m9t04u_02_odBoxOk 4
      ⟨7519, 7775, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_144 :
    m9t04u_02_odBoxOk 4
      ⟨7775, 8031, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_145 :
    m9t04u_02_odBoxOk 4
      ⟨8031, 8287, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_146 :
    m9t04u_02_odBoxOk 4
      ⟨8287, 8543, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_147 :
    m9t04u_02_odBoxOk 4
      ⟨8543, 8799, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_148 :
    m9t04u_02_odBoxOk 4
      ⟨8799, 9055, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_149 :
    m9t04u_02_odBoxOk 4
      ⟨9055, 9311, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_150 :
    m9t04u_02_odBoxOk 4
      ⟨9311, 9567, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_151 :
    m9t04u_02_odBoxOk 4
      ⟨9567, 9823, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_152 :
    m9t04u_02_odBoxOk 4
      ⟨9823, 10335, 256, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_153 :
    m9t04u_02_odBoxOk 4
      ⟨10335, 10847, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_154 :
    m9t04u_02_odBoxOk 4
      ⟨10847, 11359, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_155 :
    m9t04u_02_odBoxOk 4
      ⟨22718, 23647, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_156 :
    m9t04u_02_odBoxOk 4
      ⟨23647, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 4
      48 1
      2231 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 4
      48 1
      5 1 (m9t04u_02_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_59 <|
  hr
private theorem m9t04u_02_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 4
      48 1
      3999 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 4
      48 1
      2231 256 (m9t04u_02_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_119 <|
  hr
private theorem m9t04u_02_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 4
      48 1
      3999 256 m9t04u_02_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od4_156 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04u_02_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 4
      48 1
      5 1 m9t04u_02_od4_boxes = true :=
  m9t04u_02_od4_ok_s0 <|
  m9t04u_02_od4_ok_s1 <|
  m9t04u_02_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
