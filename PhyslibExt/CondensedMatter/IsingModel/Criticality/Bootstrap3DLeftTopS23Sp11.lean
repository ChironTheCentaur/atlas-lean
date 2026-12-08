/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS23Core

/-!
# Single Spin Chunk 11 for `[0.5044, 0.5048] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..24]` for `ltS23` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS23_sp24_0 :
    ltS23_boxOk 24 ⟨800, 801, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_1 :
    ltS23_boxOk 24 ⟨801, 802, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_2 :
    ltS23_boxOk 24 ⟨802, 803, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_3 :
    ltS23_boxOk 24 ⟨803, 804, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_4 :
    ltS23_boxOk 24 ⟨804, 805, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_5 :
    ltS23_boxOk 24 ⟨805, 806, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_6 :
    ltS23_boxOk 24 ⟨806, 807, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_7 :
    ltS23_boxOk 24 ⟨807, 808, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_8 :
    ltS23_boxOk 24 ⟨808, 809, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_9 :
    ltS23_boxOk 24 ⟨809, 811, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_10 :
    ltS23_boxOk 24 ⟨811, 813, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_11 :
    ltS23_boxOk 24 ⟨813, 815, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_12 :
    ltS23_boxOk 24 ⟨815, 817, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_13 :
    ltS23_boxOk 24 ⟨817, 819, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_14 :
    ltS23_boxOk 24 ⟨819, 821, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_15 :
    ltS23_boxOk 24 ⟨821, 823, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_16 :
    ltS23_boxOk 24 ⟨823, 825, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_17 :
    ltS23_boxOk 24 ⟨825, 827, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_18 :
    ltS23_boxOk 24 ⟨827, 829, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_19 :
    ltS23_boxOk 24 ⟨829, 831, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_20 :
    ltS23_boxOk 24 ⟨831, 833, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_21 :
    ltS23_boxOk 24 ⟨833, 835, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_22 :
    ltS23_boxOk 24 ⟨835, 837, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_23 :
    ltS23_boxOk 24 ⟨837, 839, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_24 :
    ltS23_boxOk 24 ⟨839, 841, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_25 :
    ltS23_boxOk 24 ⟨841, 843, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_26 :
    ltS23_boxOk 24 ⟨843, 845, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_27 :
    ltS23_boxOk 24 ⟨845, 847, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_28 :
    ltS23_boxOk 24 ⟨847, 849, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_29 :
    ltS23_boxOk 24 ⟨849, 851, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_30 :
    ltS23_boxOk 24 ⟨851, 853, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_31 :
    ltS23_boxOk 24 ⟨853, 855, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_32 :
    ltS23_boxOk 24 ⟨855, 857, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_33 :
    ltS23_boxOk 24 ⟨857, 859, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_34 :
    ltS23_boxOk 24 ⟨859, 861, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_35 :
    ltS23_boxOk 24 ⟨861, 863, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_36 :
    ltS23_boxOk 24 ⟨863, 865, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_37 :
    ltS23_boxOk 24 ⟨865, 869, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_38 :
    ltS23_boxOk 24 ⟨869, 873, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_39 :
    ltS23_boxOk 24 ⟨873, 877, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_40 :
    ltS23_boxOk 24 ⟨877, 881, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_41 :
    ltS23_boxOk 24 ⟨881, 885, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_42 :
    ltS23_boxOk 24 ⟨885, 889, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_43 :
    ltS23_boxOk 24 ⟨889, 893, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_44 :
    ltS23_boxOk 24 ⟨893, 897, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_45 :
    ltS23_boxOk 24 ⟨897, 901, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_46 :
    ltS23_boxOk 24 ⟨901, 905, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_47 :
    ltS23_boxOk 24 ⟨905, 909, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_48 :
    ltS23_boxOk 24 ⟨909, 913, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_49 :
    ltS23_boxOk 24 ⟨913, 917, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_50 :
    ltS23_boxOk 24 ⟨917, 921, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_51 :
    ltS23_boxOk 24 ⟨921, 925, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_52 :
    ltS23_boxOk 24 ⟨925, 929, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_53 :
    ltS23_boxOk 24 ⟨929, 933, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_54 :
    ltS23_boxOk 24 ⟨933, 937, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_55 :
    ltS23_boxOk 24 ⟨937, 941, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_56 :
    ltS23_boxOk 24 ⟨941, 945, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_57 :
    ltS23_boxOk 24 ⟨945, 949, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_58 :
    ltS23_boxOk 24 ⟨949, 953, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_59 :
    ltS23_boxOk 24 ⟨953, 957, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_60 :
    ltS23_boxOk 24 ⟨957, 961, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_61 :
    ltS23_boxOk 24 ⟨961, 965, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_62 :
    ltS23_boxOk 24 ⟨965, 969, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_63 :
    ltS23_boxOk 24 ⟨969, 973, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_64 :
    ltS23_boxOk 24 ⟨973, 977, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_65 :
    ltS23_boxOk 24 ⟨977, 985, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_66 :
    ltS23_boxOk 24 ⟨985, 993, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_67 :
    ltS23_boxOk 24 ⟨993, 1001, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_68 :
    ltS23_boxOk 24 ⟨1001, 1009, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_69 :
    ltS23_boxOk 24 ⟨1009, 1017, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_70 :
    ltS23_boxOk 24 ⟨1017, 1025, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_71 :
    ltS23_boxOk 24 ⟨1025, 1033, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_72 :
    ltS23_boxOk 24 ⟨1033, 1041, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_73 :
    ltS23_boxOk 24 ⟨1041, 1049, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_74 :
    ltS23_boxOk 24 ⟨1049, 1057, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_75 :
    ltS23_boxOk 24 ⟨1057, 1065, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_76 :
    ltS23_boxOk 24 ⟨1065, 1073, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_77 :
    ltS23_boxOk 24 ⟨1073, 1081, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_78 :
    ltS23_boxOk 24 ⟨1081, 1089, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_79 :
    ltS23_boxOk 24 ⟨1089, 1097, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_80 :
    ltS23_boxOk 24 ⟨1097, 1105, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_81 :
    ltS23_boxOk 24 ⟨1105, 1113, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_82 :
    ltS23_boxOk 24 ⟨1113, 1121, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_83 :
    ltS23_boxOk 24 ⟨1121, 1129, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_84 :
    ltS23_boxOk 24 ⟨1129, 1137, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_85 :
    ltS23_boxOk 24 ⟨1137, 1145, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_86 :
    ltS23_boxOk 24 ⟨1145, 1153, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_87 :
    ltS23_boxOk 24 ⟨1153, 1169, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_88 :
    ltS23_boxOk 24 ⟨1169, 1185, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_89 :
    ltS23_boxOk 24 ⟨1185, 1201, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_90 :
    ltS23_boxOk 24 ⟨1201, 1217, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_91 :
    ltS23_boxOk 24 ⟨1217, 1233, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_92 :
    ltS23_boxOk 24 ⟨1233, 1249, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_93 :
    ltS23_boxOk 24 ⟨1249, 1265, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_94 :
    ltS23_boxOk 24 ⟨1265, 1281, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_95 :
    ltS23_boxOk 24 ⟨1281, 1297, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_96 :
    ltS23_boxOk 24 ⟨1297, 1313, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_97 :
    ltS23_boxOk 24 ⟨1313, 1329, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_98 :
    ltS23_boxOk 24 ⟨1329, 1345, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_99 :
    ltS23_boxOk 24 ⟨1345, 1361, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_100 :
    ltS23_boxOk 24 ⟨1361, 1377, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_101 :
    ltS23_boxOk 24 ⟨1377, 1393, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_102 :
    ltS23_boxOk 24 ⟨1393, 1409, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_103 :
    ltS23_boxOk 24 ⟨1409, 1425, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_104 :
    ltS23_boxOk 24 ⟨1425, 1441, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_105 :
    ltS23_boxOk 24 ⟨1441, 1457, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_106 :
    ltS23_boxOk 24 ⟨1457, 1473, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_107 :
    ltS23_boxOk 24 ⟨1473, 1505, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_108 :
    ltS23_boxOk 24 ⟨1505, 1537, 32, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_109 :
    ltS23_boxOk 24 ⟨1537, 1569, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_110 :
    ltS23_boxOk 24 ⟨1569, 1601, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_111 :
    ltS23_boxOk 24 ⟨1601, 1633, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_112 :
    ltS23_boxOk 24 ⟨1633, 1665, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_113 :
    ltS23_boxOk 24 ⟨1665, 1697, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_114 :
    ltS23_boxOk 24 ⟨1697, 1729, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_115 :
    ltS23_boxOk 24 ⟨1729, 1761, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_116 :
    ltS23_boxOk 24 ⟨1761, 1793, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_117 :
    ltS23_boxOk 24 ⟨1793, 1825, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_118 :
    ltS23_boxOk 24 ⟨1825, 1857, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_119 :
    ltS23_boxOk 24 ⟨3714, 3777, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_120 :
    ltS23_boxOk 24 ⟨3777, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp24_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      24 60 1
      957 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      24 60 1
      25 1 (ltS23_sp24_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_59 <|
  hr
private theorem ltS23_sp24_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      24 60 1
      3777 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      24 60 1
      957 32 (ltS23_sp24_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_119 <|
  hr
private theorem ltS23_sp24_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      24 60 1
      3777 64 ltS23_sp24_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp24_120 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS23_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      24 60 1
      25 1 ltS23_sp24_boxes = true :=
  ltS23_sp24_ok_s0 <|
  ltS23_sp24_ok_s1 <|
  ltS23_sp24_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
