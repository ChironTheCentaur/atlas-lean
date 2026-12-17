/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103abaCore

/-!
# Mixed Odd Chunk 5 for `[0.514625,0.515]x[1.365,1.365375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7hr1_03aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03aba_od5_0 :
    m7hr1_03aba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_1 :
    m7hr1_03aba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_2 :
    m7hr1_03aba_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_3 :
    m7hr1_03aba_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_4 :
    m7hr1_03aba_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_5 :
    m7hr1_03aba_odBoxOk 5
      ⟨199, 200, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_6 :
    m7hr1_03aba_odBoxOk 5
      ⟨400, 401, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_7 :
    m7hr1_03aba_odBoxOk 5
      ⟨401, 402, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_8 :
    m7hr1_03aba_odBoxOk 5
      ⟨402, 403, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_9 :
    m7hr1_03aba_odBoxOk 5
      ⟨806, 807, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_10 :
    m7hr1_03aba_odBoxOk 5
      ⟨807, 808, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_11 :
    m7hr1_03aba_odBoxOk 5
      ⟨808, 809, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_12 :
    m7hr1_03aba_odBoxOk 5
      ⟨809, 810, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_13 :
    m7hr1_03aba_odBoxOk 5
      ⟨810, 811, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_14 :
    m7hr1_03aba_odBoxOk 5
      ⟨811, 812, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_15 :
    m7hr1_03aba_odBoxOk 5
      ⟨812, 813, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_16 :
    m7hr1_03aba_odBoxOk 5
      ⟨813, 814, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_17 :
    m7hr1_03aba_odBoxOk 5
      ⟨814, 815, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_18 :
    m7hr1_03aba_odBoxOk 5
      ⟨815, 817, 128, 42, 19, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_19 :
    m7hr1_03aba_odBoxOk 5
      ⟨817, 819, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_20 :
    m7hr1_03aba_odBoxOk 5
      ⟨819, 821, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_21 :
    m7hr1_03aba_odBoxOk 5
      ⟨821, 823, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_22 :
    m7hr1_03aba_odBoxOk 5
      ⟨823, 825, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_23 :
    m7hr1_03aba_odBoxOk 5
      ⟨825, 827, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_24 :
    m7hr1_03aba_odBoxOk 5
      ⟨827, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_25 :
    m7hr1_03aba_odBoxOk 5
      ⟨831, 835, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_26 :
    m7hr1_03aba_odBoxOk 5
      ⟨835, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_27 :
    m7hr1_03aba_odBoxOk 5
      ⟨837, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_28 :
    m7hr1_03aba_odBoxOk 5
      ⟨839, 841, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_29 :
    m7hr1_03aba_odBoxOk 5
      ⟨841, 845, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_30 :
    m7hr1_03aba_odBoxOk 5
      ⟨845, 849, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_31 :
    m7hr1_03aba_odBoxOk 5
      ⟨849, 853, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_32 :
    m7hr1_03aba_odBoxOk 5
      ⟨853, 857, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_33 :
    m7hr1_03aba_odBoxOk 5
      ⟨857, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_34 :
    m7hr1_03aba_odBoxOk 5
      ⟨861, 865, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_35 :
    m7hr1_03aba_odBoxOk 5
      ⟨865, 869, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_36 :
    m7hr1_03aba_odBoxOk 5
      ⟨869, 871, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_37 :
    m7hr1_03aba_odBoxOk 5
      ⟨871, 873, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_38 :
    m7hr1_03aba_odBoxOk 5
      ⟨873, 875, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_39 :
    m7hr1_03aba_odBoxOk 5
      ⟨875, 877, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_40 :
    m7hr1_03aba_odBoxOk 5
      ⟨877, 879, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_41 :
    m7hr1_03aba_odBoxOk 5
      ⟨879, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_42 :
    m7hr1_03aba_odBoxOk 5
      ⟨881, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_43 :
    m7hr1_03aba_odBoxOk 5
      ⟨883, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_44 :
    m7hr1_03aba_odBoxOk 5
      ⟨885, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_45 :
    m7hr1_03aba_odBoxOk 5
      ⟨887, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_46 :
    m7hr1_03aba_odBoxOk 5
      ⟨889, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_47 :
    m7hr1_03aba_odBoxOk 5
      ⟨891, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_48 :
    m7hr1_03aba_odBoxOk 5
      ⟨893, 895, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_49 :
    m7hr1_03aba_odBoxOk 5
      ⟨895, 897, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_50 :
    m7hr1_03aba_odBoxOk 5
      ⟨897, 899, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_51 :
    m7hr1_03aba_odBoxOk 5
      ⟨899, 903, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_52 :
    m7hr1_03aba_odBoxOk 5
      ⟨903, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_53 :
    m7hr1_03aba_odBoxOk 5
      ⟨907, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_54 :
    m7hr1_03aba_odBoxOk 5
      ⟨911, 915, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_55 :
    m7hr1_03aba_odBoxOk 5
      ⟨915, 919, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_56 :
    m7hr1_03aba_odBoxOk 5
      ⟨919, 923, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_57 :
    m7hr1_03aba_odBoxOk 5
      ⟨923, 927, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_58 :
    m7hr1_03aba_odBoxOk 5
      ⟨927, 935, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_59 :
    m7hr1_03aba_odBoxOk 5
      ⟨935, 943, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_60 :
    m7hr1_03aba_odBoxOk 5
      ⟨943, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_61 :
    m7hr1_03aba_odBoxOk 5
      ⟨951, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_62 :
    m7hr1_03aba_odBoxOk 5
      ⟨959, 967, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_63 :
    m7hr1_03aba_odBoxOk 5
      ⟨967, 975, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_64 :
    m7hr1_03aba_odBoxOk 5
      ⟨975, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_65 :
    m7hr1_03aba_odBoxOk 5
      ⟨991, 1007, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_66 :
    m7hr1_03aba_odBoxOk 5
      ⟨1007, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_67 :
    m7hr1_03aba_odBoxOk 5
      ⟨1023, 1039, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_68 :
    m7hr1_03aba_odBoxOk 5
      ⟨1039, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_69 :
    m7hr1_03aba_odBoxOk 5
      ⟨1055, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_70 :
    m7hr1_03aba_odBoxOk 5
      ⟨1071, 1087, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_71 :
    m7hr1_03aba_odBoxOk 5
      ⟨1087, 1119, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_72 :
    m7hr1_03aba_odBoxOk 5
      ⟨1119, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_73 :
    m7hr1_03aba_odBoxOk 5
      ⟨1151, 1183, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_74 :
    m7hr1_03aba_odBoxOk 5
      ⟨1183, 1215, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_75 :
    m7hr1_03aba_odBoxOk 5
      ⟨1215, 1247, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_76 :
    m7hr1_03aba_odBoxOk 5
      ⟨1247, 1279, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_77 :
    m7hr1_03aba_odBoxOk 5
      ⟨1279, 1311, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_78 :
    m7hr1_03aba_odBoxOk 5
      ⟨1311, 1343, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_79 :
    m7hr1_03aba_odBoxOk 5
      ⟨1343, 1407, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_80 :
    m7hr1_03aba_odBoxOk 5
      ⟨1407, 1471, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_81 :
    m7hr1_03aba_odBoxOk 5
      ⟨1471, 1535, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_82 :
    m7hr1_03aba_odBoxOk 5
      ⟨1535, 1599, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_83 :
    m7hr1_03aba_odBoxOk 5
      ⟨1599, 1663, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_84 :
    m7hr1_03aba_odBoxOk 5
      ⟨1663, 1727, 128, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_85 :
    m7hr1_03aba_odBoxOk 5
      ⟨1727, 1791, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_86 :
    m7hr1_03aba_odBoxOk 5
      ⟨1791, 1855, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_87 :
    m7hr1_03aba_odBoxOk 5
      ⟨1855, 1919, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_88 :
    m7hr1_03aba_odBoxOk 5
      ⟨1919, 2047, 128, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_89 :
    m7hr1_03aba_odBoxOk 5
      ⟨2047, 2175, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_90 :
    m7hr1_03aba_odBoxOk 5
      ⟨2175, 2303, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_91 :
    m7hr1_03aba_odBoxOk 5
      ⟨2303, 2431, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_92 :
    m7hr1_03aba_odBoxOk 5
      ⟨2431, 2559, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_93 :
    m7hr1_03aba_odBoxOk 5
      ⟨2559, 2687, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_94 :
    m7hr1_03aba_odBoxOk 5
      ⟨2687, 2815, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_95 :
    m7hr1_03aba_odBoxOk 5
      ⟨2815, 2943, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_96 :
    m7hr1_03aba_odBoxOk 5
      ⟨2943, 3071, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_97 :
    m7hr1_03aba_odBoxOk 5
      ⟨3071, 3199, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_98 :
    m7hr1_03aba_odBoxOk 5
      ⟨3199, 3455, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_99 :
    m7hr1_03aba_odBoxOk 5
      ⟨3455, 3711, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_100 :
    m7hr1_03aba_odBoxOk 5
      ⟨3711, 3967, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_101 :
    m7hr1_03aba_odBoxOk 5
      ⟨3967, 4223, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_102 :
    m7hr1_03aba_odBoxOk 5
      ⟨4223, 4479, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_103 :
    m7hr1_03aba_odBoxOk 5
      ⟨4479, 4735, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_104 :
    m7hr1_03aba_odBoxOk 5
      ⟨4735, 4991, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_105 :
    m7hr1_03aba_odBoxOk 5
      ⟨4991, 5247, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_106 :
    m7hr1_03aba_odBoxOk 5
      ⟨5247, 5503, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_107 :
    m7hr1_03aba_odBoxOk 5
      ⟨5503, 5759, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_108 :
    m7hr1_03aba_odBoxOk 5
      ⟨5759, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 5
      48 1
      943 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 5
      48 1
      6 1 (m7hr1_03aba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_59 <|
  hr
private theorem m7hr1_03aba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 5
      48 1
      943 128 m7hr1_03aba_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od5_108 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_03aba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 5
      48 1
      6 1 m7hr1_03aba_od5_boxes = true :=
  m7hr1_03aba_od5_ok_s0 <|
  m7hr1_03aba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
