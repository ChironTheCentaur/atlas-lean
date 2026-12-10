/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103abbCore

/-!
# Mixed Odd Chunk 5 for `[0.514625,0.515]x[1.365375,1.36575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7hr1_03abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03abb_od5_0 :
    m7hr1_03abb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_1 :
    m7hr1_03abb_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_2 :
    m7hr1_03abb_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_3 :
    m7hr1_03abb_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_4 :
    m7hr1_03abb_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_5 :
    m7hr1_03abb_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_6 :
    m7hr1_03abb_odBoxOk 5
      ⟨400, 401, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_7 :
    m7hr1_03abb_odBoxOk 5
      ⟨401, 402, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_8 :
    m7hr1_03abb_odBoxOk 5
      ⟨402, 403, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_9 :
    m7hr1_03abb_odBoxOk 5
      ⟨403, 404, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_10 :
    m7hr1_03abb_odBoxOk 5
      ⟨404, 405, 64, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_11 :
    m7hr1_03abb_odBoxOk 5
      ⟨810, 811, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_12 :
    m7hr1_03abb_odBoxOk 5
      ⟨811, 812, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_13 :
    m7hr1_03abb_odBoxOk 5
      ⟨812, 813, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_14 :
    m7hr1_03abb_odBoxOk 5
      ⟨813, 815, 128, 42, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_15 :
    m7hr1_03abb_odBoxOk 5
      ⟨815, 817, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_16 :
    m7hr1_03abb_odBoxOk 5
      ⟨817, 819, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_17 :
    m7hr1_03abb_odBoxOk 5
      ⟨819, 821, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_18 :
    m7hr1_03abb_odBoxOk 5
      ⟨821, 823, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_19 :
    m7hr1_03abb_odBoxOk 5
      ⟨823, 825, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_20 :
    m7hr1_03abb_odBoxOk 5
      ⟨825, 827, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_21 :
    m7hr1_03abb_odBoxOk 5
      ⟨827, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_22 :
    m7hr1_03abb_odBoxOk 5
      ⟨831, 835, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_23 :
    m7hr1_03abb_odBoxOk 5
      ⟨835, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_24 :
    m7hr1_03abb_odBoxOk 5
      ⟨837, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_25 :
    m7hr1_03abb_odBoxOk 5
      ⟨839, 843, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_26 :
    m7hr1_03abb_odBoxOk 5
      ⟨843, 847, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_27 :
    m7hr1_03abb_odBoxOk 5
      ⟨847, 851, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_28 :
    m7hr1_03abb_odBoxOk 5
      ⟨851, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_29 :
    m7hr1_03abb_odBoxOk 5
      ⟨855, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_30 :
    m7hr1_03abb_odBoxOk 5
      ⟨859, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_31 :
    m7hr1_03abb_odBoxOk 5
      ⟨863, 867, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_32 :
    m7hr1_03abb_odBoxOk 5
      ⟨867, 869, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_33 :
    m7hr1_03abb_odBoxOk 5
      ⟨869, 871, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_34 :
    m7hr1_03abb_odBoxOk 5
      ⟨871, 873, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_35 :
    m7hr1_03abb_odBoxOk 5
      ⟨873, 875, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_36 :
    m7hr1_03abb_odBoxOk 5
      ⟨875, 877, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_37 :
    m7hr1_03abb_odBoxOk 5
      ⟨877, 879, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_38 :
    m7hr1_03abb_odBoxOk 5
      ⟨879, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_39 :
    m7hr1_03abb_odBoxOk 5
      ⟨881, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_40 :
    m7hr1_03abb_odBoxOk 5
      ⟨883, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_41 :
    m7hr1_03abb_odBoxOk 5
      ⟨885, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_42 :
    m7hr1_03abb_odBoxOk 5
      ⟨887, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_43 :
    m7hr1_03abb_odBoxOk 5
      ⟨889, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_44 :
    m7hr1_03abb_odBoxOk 5
      ⟨891, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_45 :
    m7hr1_03abb_odBoxOk 5
      ⟨893, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_46 :
    m7hr1_03abb_odBoxOk 5
      ⟨895, 897, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_47 :
    m7hr1_03abb_odBoxOk 5
      ⟨897, 899, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_48 :
    m7hr1_03abb_odBoxOk 5
      ⟨899, 901, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_49 :
    m7hr1_03abb_odBoxOk 5
      ⟨901, 905, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_50 :
    m7hr1_03abb_odBoxOk 5
      ⟨905, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_51 :
    m7hr1_03abb_odBoxOk 5
      ⟨909, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_52 :
    m7hr1_03abb_odBoxOk 5
      ⟨913, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_53 :
    m7hr1_03abb_odBoxOk 5
      ⟨917, 921, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_54 :
    m7hr1_03abb_odBoxOk 5
      ⟨921, 925, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_55 :
    m7hr1_03abb_odBoxOk 5
      ⟨925, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_56 :
    m7hr1_03abb_odBoxOk 5
      ⟨929, 937, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_57 :
    m7hr1_03abb_odBoxOk 5
      ⟨937, 945, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_58 :
    m7hr1_03abb_odBoxOk 5
      ⟨945, 953, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_59 :
    m7hr1_03abb_odBoxOk 5
      ⟨953, 961, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_60 :
    m7hr1_03abb_odBoxOk 5
      ⟨961, 969, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_61 :
    m7hr1_03abb_odBoxOk 5
      ⟨969, 977, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_62 :
    m7hr1_03abb_odBoxOk 5
      ⟨977, 993, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_63 :
    m7hr1_03abb_odBoxOk 5
      ⟨993, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_64 :
    m7hr1_03abb_odBoxOk 5
      ⟨1009, 1025, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_65 :
    m7hr1_03abb_odBoxOk 5
      ⟨1025, 1041, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_66 :
    m7hr1_03abb_odBoxOk 5
      ⟨1041, 1057, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_67 :
    m7hr1_03abb_odBoxOk 5
      ⟨1057, 1073, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_68 :
    m7hr1_03abb_odBoxOk 5
      ⟨1073, 1089, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_69 :
    m7hr1_03abb_odBoxOk 5
      ⟨1089, 1121, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_70 :
    m7hr1_03abb_odBoxOk 5
      ⟨1121, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_71 :
    m7hr1_03abb_odBoxOk 5
      ⟨1153, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_72 :
    m7hr1_03abb_odBoxOk 5
      ⟨1185, 1217, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_73 :
    m7hr1_03abb_odBoxOk 5
      ⟨1217, 1249, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_74 :
    m7hr1_03abb_odBoxOk 5
      ⟨1249, 1281, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_75 :
    m7hr1_03abb_odBoxOk 5
      ⟨1281, 1313, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_76 :
    m7hr1_03abb_odBoxOk 5
      ⟨1313, 1345, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_77 :
    m7hr1_03abb_odBoxOk 5
      ⟨1345, 1409, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_78 :
    m7hr1_03abb_odBoxOk 5
      ⟨1409, 1473, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_79 :
    m7hr1_03abb_odBoxOk 5
      ⟨1473, 1537, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_80 :
    m7hr1_03abb_odBoxOk 5
      ⟨1537, 1601, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_81 :
    m7hr1_03abb_odBoxOk 5
      ⟨1601, 1665, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_82 :
    m7hr1_03abb_odBoxOk 5
      ⟨1665, 1729, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_83 :
    m7hr1_03abb_odBoxOk 5
      ⟨1729, 1793, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_84 :
    m7hr1_03abb_odBoxOk 5
      ⟨1793, 1857, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_85 :
    m7hr1_03abb_odBoxOk 5
      ⟨1857, 1921, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_86 :
    m7hr1_03abb_odBoxOk 5
      ⟨1921, 2049, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_87 :
    m7hr1_03abb_odBoxOk 5
      ⟨2049, 2177, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_88 :
    m7hr1_03abb_odBoxOk 5
      ⟨2177, 2305, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_89 :
    m7hr1_03abb_odBoxOk 5
      ⟨2305, 2433, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_90 :
    m7hr1_03abb_odBoxOk 5
      ⟨2433, 2561, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_91 :
    m7hr1_03abb_odBoxOk 5
      ⟨2561, 2689, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_92 :
    m7hr1_03abb_odBoxOk 5
      ⟨2689, 2817, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_93 :
    m7hr1_03abb_odBoxOk 5
      ⟨2817, 2945, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_94 :
    m7hr1_03abb_odBoxOk 5
      ⟨2945, 3073, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_95 :
    m7hr1_03abb_odBoxOk 5
      ⟨3073, 3201, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_96 :
    m7hr1_03abb_odBoxOk 5
      ⟨3201, 3457, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_97 :
    m7hr1_03abb_odBoxOk 5
      ⟨3457, 3713, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_98 :
    m7hr1_03abb_odBoxOk 5
      ⟨3713, 3969, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_99 :
    m7hr1_03abb_odBoxOk 5
      ⟨3969, 4225, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_100 :
    m7hr1_03abb_odBoxOk 5
      ⟨4225, 4481, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_101 :
    m7hr1_03abb_odBoxOk 5
      ⟨4481, 4737, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_102 :
    m7hr1_03abb_odBoxOk 5
      ⟨4737, 4993, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_103 :
    m7hr1_03abb_odBoxOk 5
      ⟨4993, 5249, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_104 :
    m7hr1_03abb_odBoxOk 5
      ⟨5249, 5505, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_105 :
    m7hr1_03abb_odBoxOk 5
      ⟨5505, 5761, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_106 :
    m7hr1_03abb_odBoxOk 5
      ⟨5761, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 5
      48 1
      961 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 5
      48 1
      6 1 (m7hr1_03abb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_59 <|
  hr
private theorem m7hr1_03abb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 5
      48 1
      961 128 m7hr1_03abb_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od5_106 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_03abb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 5
      48 1
      6 1 m7hr1_03abb_od5_boxes = true :=
  m7hr1_03abb_od5_ok_s0 <|
  m7hr1_03abb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
