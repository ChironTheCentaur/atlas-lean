/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baCore

/-!
# Mixed Odd Chunk 1 for `[0.51805,0.5184]x[1.390688,1.391094]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b5bh_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_07ba_od1_0 :
    b5bh_07ba_odBoxOk 1
      ⟨512, 513, 256, 52, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_1 :
    b5bh_07ba_odBoxOk 1
      ⟨513, 515, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_2 :
    b5bh_07ba_odBoxOk 1
      ⟨515, 519, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_3 :
    b5bh_07ba_odBoxOk 1
      ⟨519, 527, 256, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_4 :
    b5bh_07ba_odBoxOk 1
      ⟨527, 543, 256, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_5 :
    b5bh_07ba_odBoxOk 1
      ⟨543, 575, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_6 :
    b5bh_07ba_odBoxOk 1
      ⟨575, 607, 256, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_7 :
    b5bh_07ba_odBoxOk 1
      ⟨607, 639, 256, 46, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_8 :
    b5bh_07ba_odBoxOk 1
      ⟨639, 671, 256, 46, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_9 :
    b5bh_07ba_odBoxOk 1
      ⟨671, 703, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_10 :
    b5bh_07ba_odBoxOk 1
      ⟨703, 735, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_11 :
    b5bh_07ba_odBoxOk 1
      ⟨735, 767, 256, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_12 :
    b5bh_07ba_odBoxOk 1
      ⟨767, 799, 256, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_13 :
    b5bh_07ba_odBoxOk 1
      ⟨799, 831, 256, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_14 :
    b5bh_07ba_odBoxOk 1
      ⟨831, 863, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_15 :
    b5bh_07ba_odBoxOk 1
      ⟨863, 895, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_16 :
    b5bh_07ba_odBoxOk 1
      ⟨895, 927, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_17 :
    b5bh_07ba_odBoxOk 1
      ⟨927, 959, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_18 :
    b5bh_07ba_odBoxOk 1
      ⟨959, 991, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_19 :
    b5bh_07ba_odBoxOk 1
      ⟨991, 1023, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_20 :
    b5bh_07ba_odBoxOk 1
      ⟨1023, 1055, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_21 :
    b5bh_07ba_odBoxOk 1
      ⟨1055, 1087, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_22 :
    b5bh_07ba_odBoxOk 1
      ⟨1087, 1119, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_23 :
    b5bh_07ba_odBoxOk 1
      ⟨1119, 1151, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_24 :
    b5bh_07ba_odBoxOk 1
      ⟨1151, 1183, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_25 :
    b5bh_07ba_odBoxOk 1
      ⟨1183, 1215, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_26 :
    b5bh_07ba_odBoxOk 1
      ⟨1215, 1247, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_27 :
    b5bh_07ba_odBoxOk 1
      ⟨1247, 1279, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_28 :
    b5bh_07ba_odBoxOk 1
      ⟨1279, 1311, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_29 :
    b5bh_07ba_odBoxOk 1
      ⟨1311, 1343, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_30 :
    b5bh_07ba_odBoxOk 1
      ⟨1343, 1375, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_31 :
    b5bh_07ba_odBoxOk 1
      ⟨1375, 1407, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_32 :
    b5bh_07ba_odBoxOk 1
      ⟨1407, 1439, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_33 :
    b5bh_07ba_odBoxOk 1
      ⟨1439, 1471, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_34 :
    b5bh_07ba_odBoxOk 1
      ⟨1471, 1503, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_35 :
    b5bh_07ba_odBoxOk 1
      ⟨1503, 1535, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_36 :
    b5bh_07ba_odBoxOk 1
      ⟨1535, 1567, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_37 :
    b5bh_07ba_odBoxOk 1
      ⟨1567, 1599, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_38 :
    b5bh_07ba_odBoxOk 1
      ⟨1599, 1631, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_39 :
    b5bh_07ba_odBoxOk 1
      ⟨1631, 1663, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_40 :
    b5bh_07ba_odBoxOk 1
      ⟨1663, 1695, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_41 :
    b5bh_07ba_odBoxOk 1
      ⟨1695, 1727, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_42 :
    b5bh_07ba_odBoxOk 1
      ⟨1727, 1759, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_43 :
    b5bh_07ba_odBoxOk 1
      ⟨1759, 1791, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_44 :
    b5bh_07ba_odBoxOk 1
      ⟨1791, 1823, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_45 :
    b5bh_07ba_odBoxOk 1
      ⟨1823, 1855, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_46 :
    b5bh_07ba_odBoxOk 1
      ⟨1855, 1887, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_47 :
    b5bh_07ba_odBoxOk 1
      ⟨1887, 1919, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_48 :
    b5bh_07ba_odBoxOk 1
      ⟨1919, 1951, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_49 :
    b5bh_07ba_odBoxOk 1
      ⟨1951, 1983, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_50 :
    b5bh_07ba_odBoxOk 1
      ⟨1983, 2015, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_51 :
    b5bh_07ba_odBoxOk 1
      ⟨2015, 2047, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_52 :
    b5bh_07ba_odBoxOk 1
      ⟨2047, 2079, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_53 :
    b5bh_07ba_odBoxOk 1
      ⟨2079, 2111, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_54 :
    b5bh_07ba_odBoxOk 1
      ⟨2111, 2143, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_55 :
    b5bh_07ba_odBoxOk 1
      ⟨2143, 2175, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_56 :
    b5bh_07ba_odBoxOk 1
      ⟨2175, 2207, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_57 :
    b5bh_07ba_odBoxOk 1
      ⟨2207, 2239, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_58 :
    b5bh_07ba_odBoxOk 1
      ⟨2239, 2271, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_59 :
    b5bh_07ba_odBoxOk 1
      ⟨2271, 2303, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_60 :
    b5bh_07ba_odBoxOk 1
      ⟨2303, 2335, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_61 :
    b5bh_07ba_odBoxOk 1
      ⟨2335, 2367, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_62 :
    b5bh_07ba_odBoxOk 1
      ⟨2367, 2399, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_63 :
    b5bh_07ba_odBoxOk 1
      ⟨2399, 2431, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_64 :
    b5bh_07ba_odBoxOk 1
      ⟨2431, 2463, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_65 :
    b5bh_07ba_odBoxOk 1
      ⟨2463, 2495, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_66 :
    b5bh_07ba_odBoxOk 1
      ⟨2495, 2527, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_67 :
    b5bh_07ba_odBoxOk 1
      ⟨2527, 2559, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_68 :
    b5bh_07ba_odBoxOk 1
      ⟨2559, 2591, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_69 :
    b5bh_07ba_odBoxOk 1
      ⟨2591, 2623, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_70 :
    b5bh_07ba_odBoxOk 1
      ⟨2623, 2655, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_71 :
    b5bh_07ba_odBoxOk 1
      ⟨2655, 2687, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_72 :
    b5bh_07ba_odBoxOk 1
      ⟨2687, 2719, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_73 :
    b5bh_07ba_odBoxOk 1
      ⟨2719, 2751, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_74 :
    b5bh_07ba_odBoxOk 1
      ⟨2751, 2783, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_75 :
    b5bh_07ba_odBoxOk 1
      ⟨2783, 2815, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_76 :
    b5bh_07ba_odBoxOk 1
      ⟨2815, 2847, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_77 :
    b5bh_07ba_odBoxOk 1
      ⟨2847, 2879, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_78 :
    b5bh_07ba_odBoxOk 1
      ⟨2879, 2911, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_79 :
    b5bh_07ba_odBoxOk 1
      ⟨2911, 2943, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_80 :
    b5bh_07ba_odBoxOk 1
      ⟨2943, 2975, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_81 :
    b5bh_07ba_odBoxOk 1
      ⟨2975, 3007, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_82 :
    b5bh_07ba_odBoxOk 1
      ⟨3007, 3039, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_83 :
    b5bh_07ba_odBoxOk 1
      ⟨3039, 3071, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_84 :
    b5bh_07ba_odBoxOk 1
      ⟨3071, 3103, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_85 :
    b5bh_07ba_odBoxOk 1
      ⟨3103, 3135, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_86 :
    b5bh_07ba_odBoxOk 1
      ⟨3135, 3167, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_87 :
    b5bh_07ba_odBoxOk 1
      ⟨3167, 3199, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_88 :
    b5bh_07ba_odBoxOk 1
      ⟨3199, 3231, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_89 :
    b5bh_07ba_odBoxOk 1
      ⟨3231, 3295, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_90 :
    b5bh_07ba_odBoxOk 1
      ⟨3295, 3359, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_91 :
    b5bh_07ba_odBoxOk 1
      ⟨3359, 3423, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_92 :
    b5bh_07ba_odBoxOk 1
      ⟨3423, 3487, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_93 :
    b5bh_07ba_odBoxOk 1
      ⟨3487, 3551, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_94 :
    b5bh_07ba_odBoxOk 1
      ⟨3551, 3615, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_95 :
    b5bh_07ba_odBoxOk 1
      ⟨3615, 3679, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_96 :
    b5bh_07ba_odBoxOk 1
      ⟨3679, 3743, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_97 :
    b5bh_07ba_odBoxOk 1
      ⟨3743, 3807, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_98 :
    b5bh_07ba_odBoxOk 1
      ⟨3807, 3871, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_99 :
    b5bh_07ba_odBoxOk 1
      ⟨3871, 3999, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_100 :
    b5bh_07ba_odBoxOk 1
      ⟨3999, 4127, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_101 :
    b5bh_07ba_odBoxOk 1
      ⟨4127, 4255, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_102 :
    b5bh_07ba_odBoxOk 1
      ⟨4255, 4383, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_103 :
    b5bh_07ba_odBoxOk 1
      ⟨4383, 4511, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_104 :
    b5bh_07ba_odBoxOk 1
      ⟨4511, 4639, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_105 :
    b5bh_07ba_odBoxOk 1
      ⟨4639, 4767, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_106 :
    b5bh_07ba_odBoxOk 1
      ⟨4767, 4895, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_107 :
    b5bh_07ba_odBoxOk 1
      ⟨4895, 5023, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_108 :
    b5bh_07ba_odBoxOk 1
      ⟨5023, 5151, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_109 :
    b5bh_07ba_odBoxOk 1
      ⟨5151, 5407, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_110 :
    b5bh_07ba_odBoxOk 1
      ⟨5407, 5663, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_111 :
    b5bh_07ba_odBoxOk 1
      ⟨5663, 5919, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_112 :
    b5bh_07ba_odBoxOk 1
      ⟨5919, 6175, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_113 :
    b5bh_07ba_odBoxOk 1
      ⟨6175, 6431, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_114 :
    b5bh_07ba_odBoxOk 1
      ⟨6431, 6687, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_115 :
    b5bh_07ba_odBoxOk 1
      ⟨6687, 6943, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_116 :
    b5bh_07ba_odBoxOk 1
      ⟨6943, 7199, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_117 :
    b5bh_07ba_odBoxOk 1
      ⟨7199, 7455, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_118 :
    b5bh_07ba_odBoxOk 1
      ⟨7455, 7967, 256, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_119 :
    b5bh_07ba_odBoxOk 1
      ⟨7967, 8479, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_120 :
    b5bh_07ba_odBoxOk 1
      ⟨8479, 8991, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_121 :
    b5bh_07ba_odBoxOk 1
      ⟨8991, 9503, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_122 :
    b5bh_07ba_odBoxOk 1
      ⟨9503, 10015, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_123 :
    b5bh_07ba_odBoxOk 1
      ⟨10015, 10527, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_124 :
    b5bh_07ba_odBoxOk 1
      ⟨10527, 11039, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_125 :
    b5bh_07ba_odBoxOk 1
      ⟨11039, 11551, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_126 :
    b5bh_07ba_odBoxOk 1
      ⟨11551, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 1
      48 1
      2303 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 1
      48 1
      2 1 (b5bh_07ba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_59 <|
  hr
private theorem b5bh_07ba_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 1
      48 1
      8479 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 1
      48 1
      2303 256 (b5bh_07ba_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_119 <|
  hr
private theorem b5bh_07ba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 1
      48 1
      8479 256 b5bh_07ba_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od1_126 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_07ba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 1
      48 1
      2 1 b5bh_07ba_od1_boxes = true :=
  b5bh_07ba_od1_ok_s0 <|
  b5bh_07ba_od1_ok_s1 <|
  b5bh_07ba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
