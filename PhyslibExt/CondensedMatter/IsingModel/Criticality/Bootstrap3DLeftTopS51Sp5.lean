/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS51Core

/-!
# Single Spin Chunk 5 for `[0.5125, 0.5130] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS51` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS51_sp12_0 :
    ltS51_boxOk 12 ⟨832, 833, 64, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_1 :
    ltS51_boxOk 12 ⟨833, 834, 64, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_2 :
    ltS51_boxOk 12 ⟨834, 835, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_3 :
    ltS51_boxOk 12 ⟨835, 836, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_4 :
    ltS51_boxOk 12 ⟨836, 837, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_5 :
    ltS51_boxOk 12 ⟨837, 838, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_6 :
    ltS51_boxOk 12 ⟨838, 839, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_7 :
    ltS51_boxOk 12 ⟨839, 840, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_8 :
    ltS51_boxOk 12 ⟨840, 841, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_9 :
    ltS51_boxOk 12 ⟨841, 842, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_10 :
    ltS51_boxOk 12 ⟨842, 843, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_11 :
    ltS51_boxOk 12 ⟨843, 844, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_12 :
    ltS51_boxOk 12 ⟨844, 845, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_13 :
    ltS51_boxOk 12 ⟨845, 846, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_14 :
    ltS51_boxOk 12 ⟨846, 847, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_15 :
    ltS51_boxOk 12 ⟨847, 848, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_16 :
    ltS51_boxOk 12 ⟨848, 849, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_17 :
    ltS51_boxOk 12 ⟨849, 850, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_18 :
    ltS51_boxOk 12 ⟨850, 851, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_19 :
    ltS51_boxOk 12 ⟨851, 852, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_20 :
    ltS51_boxOk 12 ⟨852, 853, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_21 :
    ltS51_boxOk 12 ⟨853, 854, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_22 :
    ltS51_boxOk 12 ⟨854, 855, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_23 :
    ltS51_boxOk 12 ⟨855, 856, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_24 :
    ltS51_boxOk 12 ⟨856, 857, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_25 :
    ltS51_boxOk 12 ⟨857, 858, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_26 :
    ltS51_boxOk 12 ⟨858, 859, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_27 :
    ltS51_boxOk 12 ⟨859, 861, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_28 :
    ltS51_boxOk 12 ⟨861, 863, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_29 :
    ltS51_boxOk 12 ⟨863, 865, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_30 :
    ltS51_boxOk 12 ⟨865, 867, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_31 :
    ltS51_boxOk 12 ⟨867, 869, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_32 :
    ltS51_boxOk 12 ⟨869, 871, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_33 :
    ltS51_boxOk 12 ⟨871, 873, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_34 :
    ltS51_boxOk 12 ⟨873, 875, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_35 :
    ltS51_boxOk 12 ⟨875, 877, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_36 :
    ltS51_boxOk 12 ⟨877, 879, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_37 :
    ltS51_boxOk 12 ⟨879, 881, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_38 :
    ltS51_boxOk 12 ⟨881, 883, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_39 :
    ltS51_boxOk 12 ⟨883, 885, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_40 :
    ltS51_boxOk 12 ⟨885, 887, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_41 :
    ltS51_boxOk 12 ⟨887, 889, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_42 :
    ltS51_boxOk 12 ⟨889, 891, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_43 :
    ltS51_boxOk 12 ⟨891, 893, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_44 :
    ltS51_boxOk 12 ⟨893, 895, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_45 :
    ltS51_boxOk 12 ⟨895, 897, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_46 :
    ltS51_boxOk 12 ⟨897, 901, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_47 :
    ltS51_boxOk 12 ⟨901, 905, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_48 :
    ltS51_boxOk 12 ⟨905, 909, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_49 :
    ltS51_boxOk 12 ⟨909, 913, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_50 :
    ltS51_boxOk 12 ⟨913, 917, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_51 :
    ltS51_boxOk 12 ⟨917, 921, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_52 :
    ltS51_boxOk 12 ⟨921, 925, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_53 :
    ltS51_boxOk 12 ⟨925, 929, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_54 :
    ltS51_boxOk 12 ⟨929, 933, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_55 :
    ltS51_boxOk 12 ⟨933, 937, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_56 :
    ltS51_boxOk 12 ⟨937, 941, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_57 :
    ltS51_boxOk 12 ⟨941, 945, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_58 :
    ltS51_boxOk 12 ⟨945, 949, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_59 :
    ltS51_boxOk 12 ⟨949, 953, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_60 :
    ltS51_boxOk 12 ⟨953, 957, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_61 :
    ltS51_boxOk 12 ⟨957, 961, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_62 :
    ltS51_boxOk 12 ⟨961, 969, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_63 :
    ltS51_boxOk 12 ⟨969, 977, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_64 :
    ltS51_boxOk 12 ⟨977, 985, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_65 :
    ltS51_boxOk 12 ⟨985, 993, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_66 :
    ltS51_boxOk 12 ⟨993, 1001, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_67 :
    ltS51_boxOk 12 ⟨1001, 1009, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_68 :
    ltS51_boxOk 12 ⟨1009, 1017, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_69 :
    ltS51_boxOk 12 ⟨1017, 1025, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_70 :
    ltS51_boxOk 12 ⟨1025, 1033, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_71 :
    ltS51_boxOk 12 ⟨1033, 1041, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_72 :
    ltS51_boxOk 12 ⟨1041, 1049, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_73 :
    ltS51_boxOk 12 ⟨1049, 1057, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_74 :
    ltS51_boxOk 12 ⟨1057, 1065, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_75 :
    ltS51_boxOk 12 ⟨1065, 1073, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_76 :
    ltS51_boxOk 12 ⟨1073, 1081, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_77 :
    ltS51_boxOk 12 ⟨1081, 1097, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_78 :
    ltS51_boxOk 12 ⟨1097, 1113, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_79 :
    ltS51_boxOk 12 ⟨1113, 1129, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_80 :
    ltS51_boxOk 12 ⟨1129, 1145, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_81 :
    ltS51_boxOk 12 ⟨1145, 1161, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_82 :
    ltS51_boxOk 12 ⟨1161, 1177, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_83 :
    ltS51_boxOk 12 ⟨1177, 1193, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_84 :
    ltS51_boxOk 12 ⟨1193, 1209, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_85 :
    ltS51_boxOk 12 ⟨1209, 1225, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_86 :
    ltS51_boxOk 12 ⟨1225, 1241, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_87 :
    ltS51_boxOk 12 ⟨1241, 1257, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_88 :
    ltS51_boxOk 12 ⟨1257, 1273, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_89 :
    ltS51_boxOk 12 ⟨1273, 1305, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_90 :
    ltS51_boxOk 12 ⟨1305, 1337, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_91 :
    ltS51_boxOk 12 ⟨1337, 1369, 64, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_92 :
    ltS51_boxOk 12 ⟨1369, 1401, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_93 :
    ltS51_boxOk 12 ⟨1401, 1433, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_94 :
    ltS51_boxOk 12 ⟨1433, 1465, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_95 :
    ltS51_boxOk 12 ⟨1465, 1497, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_96 :
    ltS51_boxOk 12 ⟨1497, 1529, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_97 :
    ltS51_boxOk 12 ⟨1529, 1561, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_98 :
    ltS51_boxOk 12 ⟨1561, 1593, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_99 :
    ltS51_boxOk 12 ⟨1593, 1625, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_100 :
    ltS51_boxOk 12 ⟨1625, 1689, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_101 :
    ltS51_boxOk 12 ⟨1689, 1753, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_102 :
    ltS51_boxOk 12 ⟨1753, 1817, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_103 :
    ltS51_boxOk 12 ⟨1817, 1881, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_104 :
    ltS51_boxOk 12 ⟨1881, 1945, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_105 :
    ltS51_boxOk 12 ⟨1945, 2009, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_106 :
    ltS51_boxOk 12 ⟨2009, 2073, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_107 :
    ltS51_boxOk 12 ⟨2073, 2137, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_108 :
    ltS51_boxOk 12 ⟨2137, 2201, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_109 :
    ltS51_boxOk 12 ⟨2201, 2265, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_110 :
    ltS51_boxOk 12 ⟨2265, 2329, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_111 :
    ltS51_boxOk 12 ⟨2329, 2457, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_112 :
    ltS51_boxOk 12 ⟨2457, 2585, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_113 :
    ltS51_boxOk 12 ⟨2585, 2713, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_114 :
    ltS51_boxOk 12 ⟨2713, 2841, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_115 :
    ltS51_boxOk 12 ⟨2841, 2969, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_116 :
    ltS51_boxOk 12 ⟨2969, 3097, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_117 :
    ltS51_boxOk 12 ⟨3097, 3225, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_118 :
    ltS51_boxOk 12 ⟨3225, 3353, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_119 :
    ltS51_boxOk 12 ⟨3353, 3481, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_120 :
    ltS51_boxOk 12 ⟨3481, 3609, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_121 :
    ltS51_boxOk 12 ⟨3609, 3840, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      12 60 1
      953 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      12 60 1
      13 1 (ltS51_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_59 <|
  hr
private theorem ltS51_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      12 60 1
      3481 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      12 60 1
      953 64 (ltS51_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_119 <|
  hr
private theorem ltS51_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      12 60 1
      3481 64 ltS51_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp12_121 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS51_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      12 60 1
      13 1 ltS51_sp12_boxes = true :=
  ltS51_sp12_ok_s0 <|
  ltS51_sp12_ok_s1 <|
  ltS51_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
