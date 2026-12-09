/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210aCore

/-!
# Single Spin Chunk 10 for `[0.505940, 0.505980] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..22]` for `ltS210a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210a_sp22_0 :
    ltS210a_boxOk 22 ⟨1472, 1473, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_1 :
    ltS210a_boxOk 22 ⟨1473, 1474, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_2 :
    ltS210a_boxOk 22 ⟨737, 738, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_3 :
    ltS210a_boxOk 22 ⟨738, 739, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_4 :
    ltS210a_boxOk 22 ⟨739, 740, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_5 :
    ltS210a_boxOk 22 ⟨740, 741, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_6 :
    ltS210a_boxOk 22 ⟨741, 742, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_7 :
    ltS210a_boxOk 22 ⟨742, 743, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_8 :
    ltS210a_boxOk 22 ⟨743, 744, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_9 :
    ltS210a_boxOk 22 ⟨744, 745, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_10 :
    ltS210a_boxOk 22 ⟨745, 746, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_11 :
    ltS210a_boxOk 22 ⟨746, 747, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_12 :
    ltS210a_boxOk 22 ⟨747, 749, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_13 :
    ltS210a_boxOk 22 ⟨749, 751, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_14 :
    ltS210a_boxOk 22 ⟨751, 753, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_15 :
    ltS210a_boxOk 22 ⟨753, 755, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_16 :
    ltS210a_boxOk 22 ⟨755, 757, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_17 :
    ltS210a_boxOk 22 ⟨757, 759, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_18 :
    ltS210a_boxOk 22 ⟨759, 761, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_19 :
    ltS210a_boxOk 22 ⟨761, 763, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_20 :
    ltS210a_boxOk 22 ⟨763, 765, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_21 :
    ltS210a_boxOk 22 ⟨765, 767, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_22 :
    ltS210a_boxOk 22 ⟨767, 769, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_23 :
    ltS210a_boxOk 22 ⟨769, 771, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_24 :
    ltS210a_boxOk 22 ⟨771, 773, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_25 :
    ltS210a_boxOk 22 ⟨773, 775, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_26 :
    ltS210a_boxOk 22 ⟨775, 777, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_27 :
    ltS210a_boxOk 22 ⟨777, 779, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_28 :
    ltS210a_boxOk 22 ⟨779, 781, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_29 :
    ltS210a_boxOk 22 ⟨781, 783, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_30 :
    ltS210a_boxOk 22 ⟨783, 785, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_31 :
    ltS210a_boxOk 22 ⟨785, 787, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_32 :
    ltS210a_boxOk 22 ⟨787, 789, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_33 :
    ltS210a_boxOk 22 ⟨789, 791, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_34 :
    ltS210a_boxOk 22 ⟨791, 793, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_35 :
    ltS210a_boxOk 22 ⟨793, 795, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_36 :
    ltS210a_boxOk 22 ⟨795, 797, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_37 :
    ltS210a_boxOk 22 ⟨797, 799, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_38 :
    ltS210a_boxOk 22 ⟨799, 801, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_39 :
    ltS210a_boxOk 22 ⟨801, 803, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_40 :
    ltS210a_boxOk 22 ⟨803, 805, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_41 :
    ltS210a_boxOk 22 ⟨805, 807, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_42 :
    ltS210a_boxOk 22 ⟨807, 809, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_43 :
    ltS210a_boxOk 22 ⟨809, 813, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_44 :
    ltS210a_boxOk 22 ⟨813, 817, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_45 :
    ltS210a_boxOk 22 ⟨817, 821, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_46 :
    ltS210a_boxOk 22 ⟨821, 825, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_47 :
    ltS210a_boxOk 22 ⟨825, 829, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_48 :
    ltS210a_boxOk 22 ⟨829, 833, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_49 :
    ltS210a_boxOk 22 ⟨833, 837, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_50 :
    ltS210a_boxOk 22 ⟨837, 841, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_51 :
    ltS210a_boxOk 22 ⟨841, 845, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_52 :
    ltS210a_boxOk 22 ⟨845, 849, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_53 :
    ltS210a_boxOk 22 ⟨849, 853, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_54 :
    ltS210a_boxOk 22 ⟨853, 857, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_55 :
    ltS210a_boxOk 22 ⟨857, 861, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_56 :
    ltS210a_boxOk 22 ⟨861, 865, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_57 :
    ltS210a_boxOk 22 ⟨865, 869, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_58 :
    ltS210a_boxOk 22 ⟨869, 873, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_59 :
    ltS210a_boxOk 22 ⟨873, 877, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_60 :
    ltS210a_boxOk 22 ⟨877, 881, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_61 :
    ltS210a_boxOk 22 ⟨881, 885, 32, 17, 6, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_62 :
    ltS210a_boxOk 22 ⟨885, 889, 32, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_63 :
    ltS210a_boxOk 22 ⟨889, 893, 32, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_64 :
    ltS210a_boxOk 22 ⟨893, 897, 32, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_65 :
    ltS210a_boxOk 22 ⟨897, 901, 32, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_66 :
    ltS210a_boxOk 22 ⟨901, 905, 32, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_67 :
    ltS210a_boxOk 22 ⟨905, 909, 32, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_68 :
    ltS210a_boxOk 22 ⟨909, 913, 32, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_69 :
    ltS210a_boxOk 22 ⟨913, 917, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_70 :
    ltS210a_boxOk 22 ⟨917, 921, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_71 :
    ltS210a_boxOk 22 ⟨921, 929, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_72 :
    ltS210a_boxOk 22 ⟨929, 937, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_73 :
    ltS210a_boxOk 22 ⟨937, 945, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_74 :
    ltS210a_boxOk 22 ⟨945, 953, 32, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_75 :
    ltS210a_boxOk 22 ⟨953, 961, 32, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_76 :
    ltS210a_boxOk 22 ⟨961, 969, 32, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_77 :
    ltS210a_boxOk 22 ⟨969, 977, 32, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_78 :
    ltS210a_boxOk 22 ⟨977, 985, 32, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_79 :
    ltS210a_boxOk 22 ⟨985, 993, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_80 :
    ltS210a_boxOk 22 ⟨993, 1001, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_81 :
    ltS210a_boxOk 22 ⟨1001, 1009, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_82 :
    ltS210a_boxOk 22 ⟨1009, 1017, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_83 :
    ltS210a_boxOk 22 ⟨1017, 1025, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_84 :
    ltS210a_boxOk 22 ⟨1025, 1033, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_85 :
    ltS210a_boxOk 22 ⟨1033, 1041, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_86 :
    ltS210a_boxOk 22 ⟨1041, 1049, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_87 :
    ltS210a_boxOk 22 ⟨1049, 1057, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_88 :
    ltS210a_boxOk 22 ⟨1057, 1065, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_89 :
    ltS210a_boxOk 22 ⟨1065, 1073, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_90 :
    ltS210a_boxOk 22 ⟨1073, 1081, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_91 :
    ltS210a_boxOk 22 ⟨1081, 1089, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_92 :
    ltS210a_boxOk 22 ⟨1089, 1097, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_93 :
    ltS210a_boxOk 22 ⟨1097, 1105, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_94 :
    ltS210a_boxOk 22 ⟨1105, 1121, 32, 13, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_95 :
    ltS210a_boxOk 22 ⟨1121, 1137, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_96 :
    ltS210a_boxOk 22 ⟨1137, 1153, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_97 :
    ltS210a_boxOk 22 ⟨1153, 1169, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_98 :
    ltS210a_boxOk 22 ⟨1169, 1185, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_99 :
    ltS210a_boxOk 22 ⟨1185, 1201, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_100 :
    ltS210a_boxOk 22 ⟨1201, 1217, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_101 :
    ltS210a_boxOk 22 ⟨1217, 1233, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_102 :
    ltS210a_boxOk 22 ⟨1233, 1249, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_103 :
    ltS210a_boxOk 22 ⟨1249, 1265, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_104 :
    ltS210a_boxOk 22 ⟨1265, 1281, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_105 :
    ltS210a_boxOk 22 ⟨1281, 1297, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_106 :
    ltS210a_boxOk 22 ⟨1297, 1313, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_107 :
    ltS210a_boxOk 22 ⟨1313, 1329, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_108 :
    ltS210a_boxOk 22 ⟨1329, 1345, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_109 :
    ltS210a_boxOk 22 ⟨1345, 1361, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_110 :
    ltS210a_boxOk 22 ⟨1361, 1377, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_111 :
    ltS210a_boxOk 22 ⟨1377, 1393, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_112 :
    ltS210a_boxOk 22 ⟨1393, 1409, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_113 :
    ltS210a_boxOk 22 ⟨1409, 1425, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_114 :
    ltS210a_boxOk 22 ⟨1425, 1457, 32, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_115 :
    ltS210a_boxOk 22 ⟨1457, 1489, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_116 :
    ltS210a_boxOk 22 ⟨1489, 1521, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_117 :
    ltS210a_boxOk 22 ⟨1521, 1553, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_118 :
    ltS210a_boxOk 22 ⟨1553, 1585, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_119 :
    ltS210a_boxOk 22 ⟨1585, 1617, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_120 :
    ltS210a_boxOk 22 ⟨1617, 1649, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_121 :
    ltS210a_boxOk 22 ⟨1649, 1681, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_122 :
    ltS210a_boxOk 22 ⟨1681, 1713, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_123 :
    ltS210a_boxOk 22 ⟨1713, 1745, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_124 :
    ltS210a_boxOk 22 ⟨1745, 1777, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_125 :
    ltS210a_boxOk 22 ⟨1777, 1809, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_126 :
    ltS210a_boxOk 22 ⟨1809, 1841, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_127 :
    ltS210a_boxOk 22 ⟨1841, 1873, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_128 :
    ltS210a_boxOk 22 ⟨1873, 1920, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp22_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      22 60 1
      877 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      22 60 1
      23 1 (ltS210a_sp22_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_59 <|
  hr
private theorem ltS210a_sp22_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      22 60 1
      1617 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      22 60 1
      877 32 (ltS210a_sp22_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_119 <|
  hr
private theorem ltS210a_sp22_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      22 60 1
      1617 32 ltS210a_sp22_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp22_128 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210a_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      22 60 1
      23 1 ltS210a_sp22_boxes = true :=
  ltS210a_sp22_ok_s0 <|
  ltS210a_sp22_ok_s1 <|
  ltS210a_sp22_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
