/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbabCore

/-!
# Mixed Odd Chunk 1 for `[0.518312,0.5184]x[1.3935,1.39375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6p1d_00bbab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00bbab_od1_0 :
    b6p1d_00bbab_odBoxOk 1
      ⟨512, 513, 256, 52, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_1 :
    b6p1d_00bbab_odBoxOk 1
      ⟨513, 515, 256, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_2 :
    b6p1d_00bbab_odBoxOk 1
      ⟨515, 519, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_3 :
    b6p1d_00bbab_odBoxOk 1
      ⟨519, 527, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_4 :
    b6p1d_00bbab_odBoxOk 1
      ⟨527, 543, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_5 :
    b6p1d_00bbab_odBoxOk 1
      ⟨543, 575, 256, 46, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_6 :
    b6p1d_00bbab_odBoxOk 1
      ⟨575, 607, 256, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_7 :
    b6p1d_00bbab_odBoxOk 1
      ⟨607, 639, 256, 46, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_8 :
    b6p1d_00bbab_odBoxOk 1
      ⟨639, 671, 256, 46, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_9 :
    b6p1d_00bbab_odBoxOk 1
      ⟨671, 703, 256, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_10 :
    b6p1d_00bbab_odBoxOk 1
      ⟨703, 735, 256, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_11 :
    b6p1d_00bbab_odBoxOk 1
      ⟨735, 767, 256, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_12 :
    b6p1d_00bbab_odBoxOk 1
      ⟨767, 799, 256, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_13 :
    b6p1d_00bbab_odBoxOk 1
      ⟨799, 831, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_14 :
    b6p1d_00bbab_odBoxOk 1
      ⟨831, 863, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_15 :
    b6p1d_00bbab_odBoxOk 1
      ⟨863, 895, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_16 :
    b6p1d_00bbab_odBoxOk 1
      ⟨895, 927, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_17 :
    b6p1d_00bbab_odBoxOk 1
      ⟨927, 959, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_18 :
    b6p1d_00bbab_odBoxOk 1
      ⟨959, 991, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_19 :
    b6p1d_00bbab_odBoxOk 1
      ⟨991, 1023, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_20 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1023, 1055, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_21 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1055, 1087, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_22 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1087, 1119, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_23 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1119, 1151, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_24 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1151, 1183, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_25 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1183, 1215, 256, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_26 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1215, 1247, 256, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_27 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1247, 1279, 256, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_28 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1279, 1311, 256, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_29 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1311, 1343, 256, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_30 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1343, 1375, 256, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_31 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1375, 1407, 256, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_32 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1407, 1439, 256, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_33 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1439, 1471, 256, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_34 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1471, 1503, 256, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_35 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1503, 1535, 256, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_36 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1535, 1567, 256, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_37 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1567, 1599, 256, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_38 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1599, 1631, 256, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_39 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1631, 1663, 256, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_40 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1663, 1695, 256, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_41 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1695, 1727, 256, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_42 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1727, 1759, 256, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_43 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1759, 1791, 256, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_44 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1791, 1823, 256, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_45 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1823, 1855, 256, 41, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_46 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1855, 1887, 256, 41, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_47 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1887, 1919, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_48 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1919, 1951, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_49 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1951, 1983, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_50 :
    b6p1d_00bbab_odBoxOk 1
      ⟨1983, 2015, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_51 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2015, 2047, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_52 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2047, 2079, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_53 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2079, 2111, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_54 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2111, 2143, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_55 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2143, 2175, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_56 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2175, 2207, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_57 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2207, 2239, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_58 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2239, 2271, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_59 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2271, 2303, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_60 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2303, 2335, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_61 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2335, 2367, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_62 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2367, 2399, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_63 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2399, 2431, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_64 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2431, 2463, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_65 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2463, 2495, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_66 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2495, 2511, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_67 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2511, 2527, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_68 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2527, 2543, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_69 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2543, 2559, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_70 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2559, 2575, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_71 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2575, 2591, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_72 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2591, 2607, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_73 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2607, 2623, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_74 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2623, 2639, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_75 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2639, 2655, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_76 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2655, 2671, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_77 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2671, 2687, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_78 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2687, 2703, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_79 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2703, 2719, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_80 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2719, 2735, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_81 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2735, 2767, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_82 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2767, 2799, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_83 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2799, 2831, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_84 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2831, 2863, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_85 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2863, 2895, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_86 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2895, 2927, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_87 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2927, 2959, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_88 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2959, 2991, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_89 :
    b6p1d_00bbab_odBoxOk 1
      ⟨2991, 3023, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_90 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3023, 3055, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_91 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3055, 3119, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_92 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3119, 3183, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_93 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3183, 3247, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_94 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3247, 3311, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_95 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3311, 3375, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_96 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3375, 3439, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_97 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3439, 3503, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_98 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3503, 3567, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_99 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3567, 3631, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_100 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3631, 3695, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_101 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3695, 3823, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_102 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3823, 3951, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_103 :
    b6p1d_00bbab_odBoxOk 1
      ⟨3951, 4079, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_104 :
    b6p1d_00bbab_odBoxOk 1
      ⟨4079, 4207, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_105 :
    b6p1d_00bbab_odBoxOk 1
      ⟨4207, 4335, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_106 :
    b6p1d_00bbab_odBoxOk 1
      ⟨4335, 4463, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_107 :
    b6p1d_00bbab_odBoxOk 1
      ⟨4463, 4591, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_108 :
    b6p1d_00bbab_odBoxOk 1
      ⟨4591, 4719, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_109 :
    b6p1d_00bbab_odBoxOk 1
      ⟨4719, 4847, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_110 :
    b6p1d_00bbab_odBoxOk 1
      ⟨4847, 4975, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_111 :
    b6p1d_00bbab_odBoxOk 1
      ⟨4975, 5231, 256, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_112 :
    b6p1d_00bbab_odBoxOk 1
      ⟨5231, 5487, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_113 :
    b6p1d_00bbab_odBoxOk 1
      ⟨5487, 5743, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_114 :
    b6p1d_00bbab_odBoxOk 1
      ⟨5743, 5999, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_115 :
    b6p1d_00bbab_odBoxOk 1
      ⟨5999, 6255, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_116 :
    b6p1d_00bbab_odBoxOk 1
      ⟨6255, 6511, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_117 :
    b6p1d_00bbab_odBoxOk 1
      ⟨6511, 6767, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_118 :
    b6p1d_00bbab_odBoxOk 1
      ⟨6767, 7023, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_119 :
    b6p1d_00bbab_odBoxOk 1
      ⟨7023, 7279, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_120 :
    b6p1d_00bbab_odBoxOk 1
      ⟨7279, 7535, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_121 :
    b6p1d_00bbab_odBoxOk 1
      ⟨7535, 8047, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_122 :
    b6p1d_00bbab_odBoxOk 1
      ⟨8047, 8559, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_123 :
    b6p1d_00bbab_odBoxOk 1
      ⟨8559, 9071, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_124 :
    b6p1d_00bbab_odBoxOk 1
      ⟨9071, 9583, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_125 :
    b6p1d_00bbab_odBoxOk 1
      ⟨9583, 10095, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_126 :
    b6p1d_00bbab_odBoxOk 1
      ⟨10095, 10607, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_127 :
    b6p1d_00bbab_odBoxOk 1
      ⟨10607, 11119, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_128 :
    b6p1d_00bbab_odBoxOk 1
      ⟨11119, 11631, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_129 :
    b6p1d_00bbab_odBoxOk 1
      ⟨11631, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 1
      48 1
      2303 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 1
      48 1
      2 1 (b6p1d_00bbab_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_59 <|
  hr
private theorem b6p1d_00bbab_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 1
      48 1
      7279 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 1
      48 1
      2303 256 (b6p1d_00bbab_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_119 <|
  hr
private theorem b6p1d_00bbab_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 1
      48 1
      7279 256 b6p1d_00bbab_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od1_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1d_00bbab_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 1
      48 1
      2 1 b6p1d_00bbab_od1_boxes = true :=
  b6p1d_00bbab_od1_ok_s0 <|
  b6p1d_00bbab_od1_ok_s1 <|
  b6p1d_00bbab_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
