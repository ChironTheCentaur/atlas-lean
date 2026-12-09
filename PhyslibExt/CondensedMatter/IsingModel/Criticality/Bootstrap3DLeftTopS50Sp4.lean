/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Core

/-!
# Single Spin Chunk 4 for `[0.5120, 0.5125] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS50` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS50_sp10_0 :
    ltS50_boxOk 10 ⟨1408, 1409, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_1 :
    ltS50_boxOk 10 ⟨1409, 1410, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_2 :
    ltS50_boxOk 10 ⟨1410, 1411, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_3 :
    ltS50_boxOk 10 ⟨1411, 1412, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_4 :
    ltS50_boxOk 10 ⟨1412, 1413, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_5 :
    ltS50_boxOk 10 ⟨1413, 1414, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_6 :
    ltS50_boxOk 10 ⟨1414, 1415, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_7 :
    ltS50_boxOk 10 ⟨1415, 1416, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_8 :
    ltS50_boxOk 10 ⟨1416, 1417, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_9 :
    ltS50_boxOk 10 ⟨1417, 1418, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_10 :
    ltS50_boxOk 10 ⟨1418, 1419, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_11 :
    ltS50_boxOk 10 ⟨1419, 1420, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_12 :
    ltS50_boxOk 10 ⟨1420, 1421, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_13 :
    ltS50_boxOk 10 ⟨1421, 1422, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_14 :
    ltS50_boxOk 10 ⟨1422, 1423, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_15 :
    ltS50_boxOk 10 ⟨1423, 1424, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_16 :
    ltS50_boxOk 10 ⟨1424, 1425, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_17 :
    ltS50_boxOk 10 ⟨1425, 1426, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_18 :
    ltS50_boxOk 10 ⟨1426, 1427, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_19 :
    ltS50_boxOk 10 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_20 :
    ltS50_boxOk 10 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_21 :
    ltS50_boxOk 10 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_22 :
    ltS50_boxOk 10 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_23 :
    ltS50_boxOk 10 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_24 :
    ltS50_boxOk 10 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_25 :
    ltS50_boxOk 10 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_26 :
    ltS50_boxOk 10 ⟨1434, 1435, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_27 :
    ltS50_boxOk 10 ⟨1435, 1436, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_28 :
    ltS50_boxOk 10 ⟨1436, 1437, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_29 :
    ltS50_boxOk 10 ⟨1437, 1438, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_30 :
    ltS50_boxOk 10 ⟨1438, 1439, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_31 :
    ltS50_boxOk 10 ⟨1439, 1440, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_32 :
    ltS50_boxOk 10 ⟨1440, 1441, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_33 :
    ltS50_boxOk 10 ⟨1441, 1442, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_34 :
    ltS50_boxOk 10 ⟨1442, 1443, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_35 :
    ltS50_boxOk 10 ⟨1443, 1444, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_36 :
    ltS50_boxOk 10 ⟨1444, 1445, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_37 :
    ltS50_boxOk 10 ⟨1445, 1446, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_38 :
    ltS50_boxOk 10 ⟨1446, 1447, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_39 :
    ltS50_boxOk 10 ⟨1447, 1448, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_40 :
    ltS50_boxOk 10 ⟨1448, 1449, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_41 :
    ltS50_boxOk 10 ⟨1449, 1450, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_42 :
    ltS50_boxOk 10 ⟨1450, 1451, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_43 :
    ltS50_boxOk 10 ⟨1451, 1452, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_44 :
    ltS50_boxOk 10 ⟨1452, 1453, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_45 :
    ltS50_boxOk 10 ⟨1453, 1454, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_46 :
    ltS50_boxOk 10 ⟨727, 728, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_47 :
    ltS50_boxOk 10 ⟨728, 729, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_48 :
    ltS50_boxOk 10 ⟨729, 730, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_49 :
    ltS50_boxOk 10 ⟨730, 731, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_50 :
    ltS50_boxOk 10 ⟨731, 732, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_51 :
    ltS50_boxOk 10 ⟨732, 733, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_52 :
    ltS50_boxOk 10 ⟨733, 734, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_53 :
    ltS50_boxOk 10 ⟨734, 735, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_54 :
    ltS50_boxOk 10 ⟨735, 736, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_55 :
    ltS50_boxOk 10 ⟨736, 737, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_56 :
    ltS50_boxOk 10 ⟨737, 738, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_57 :
    ltS50_boxOk 10 ⟨738, 739, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_58 :
    ltS50_boxOk 10 ⟨739, 740, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_59 :
    ltS50_boxOk 10 ⟨740, 741, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_60 :
    ltS50_boxOk 10 ⟨741, 742, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_61 :
    ltS50_boxOk 10 ⟨742, 743, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_62 :
    ltS50_boxOk 10 ⟨743, 744, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_63 :
    ltS50_boxOk 10 ⟨744, 745, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_64 :
    ltS50_boxOk 10 ⟨745, 746, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_65 :
    ltS50_boxOk 10 ⟨746, 747, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_66 :
    ltS50_boxOk 10 ⟨747, 748, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_67 :
    ltS50_boxOk 10 ⟨748, 749, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_68 :
    ltS50_boxOk 10 ⟨749, 750, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_69 :
    ltS50_boxOk 10 ⟨750, 751, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_70 :
    ltS50_boxOk 10 ⟨751, 752, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_71 :
    ltS50_boxOk 10 ⟨752, 753, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_72 :
    ltS50_boxOk 10 ⟨753, 754, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_73 :
    ltS50_boxOk 10 ⟨754, 755, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_74 :
    ltS50_boxOk 10 ⟨755, 756, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_75 :
    ltS50_boxOk 10 ⟨756, 757, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_76 :
    ltS50_boxOk 10 ⟨757, 758, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_77 :
    ltS50_boxOk 10 ⟨758, 759, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_78 :
    ltS50_boxOk 10 ⟨759, 760, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_79 :
    ltS50_boxOk 10 ⟨760, 761, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_80 :
    ltS50_boxOk 10 ⟨761, 762, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_81 :
    ltS50_boxOk 10 ⟨762, 763, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_82 :
    ltS50_boxOk 10 ⟨763, 764, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_83 :
    ltS50_boxOk 10 ⟨764, 765, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_84 :
    ltS50_boxOk 10 ⟨765, 766, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_85 :
    ltS50_boxOk 10 ⟨766, 767, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_86 :
    ltS50_boxOk 10 ⟨767, 768, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_87 :
    ltS50_boxOk 10 ⟨768, 769, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_88 :
    ltS50_boxOk 10 ⟨769, 770, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_89 :
    ltS50_boxOk 10 ⟨770, 771, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_90 :
    ltS50_boxOk 10 ⟨771, 772, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_91 :
    ltS50_boxOk 10 ⟨772, 773, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_92 :
    ltS50_boxOk 10 ⟨773, 774, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_93 :
    ltS50_boxOk 10 ⟨774, 775, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_94 :
    ltS50_boxOk 10 ⟨775, 776, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_95 :
    ltS50_boxOk 10 ⟨776, 777, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_96 :
    ltS50_boxOk 10 ⟨777, 779, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_97 :
    ltS50_boxOk 10 ⟨779, 781, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_98 :
    ltS50_boxOk 10 ⟨781, 783, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_99 :
    ltS50_boxOk 10 ⟨783, 785, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_100 :
    ltS50_boxOk 10 ⟨785, 787, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_101 :
    ltS50_boxOk 10 ⟨787, 789, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_102 :
    ltS50_boxOk 10 ⟨789, 791, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_103 :
    ltS50_boxOk 10 ⟨791, 793, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_104 :
    ltS50_boxOk 10 ⟨793, 795, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_105 :
    ltS50_boxOk 10 ⟨795, 797, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_106 :
    ltS50_boxOk 10 ⟨797, 799, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_107 :
    ltS50_boxOk 10 ⟨799, 801, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_108 :
    ltS50_boxOk 10 ⟨801, 803, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_109 :
    ltS50_boxOk 10 ⟨803, 805, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_110 :
    ltS50_boxOk 10 ⟨805, 807, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_111 :
    ltS50_boxOk 10 ⟨807, 809, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_112 :
    ltS50_boxOk 10 ⟨809, 811, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_113 :
    ltS50_boxOk 10 ⟨811, 813, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_114 :
    ltS50_boxOk 10 ⟨813, 815, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_115 :
    ltS50_boxOk 10 ⟨815, 817, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_116 :
    ltS50_boxOk 10 ⟨817, 821, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_117 :
    ltS50_boxOk 10 ⟨821, 825, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_118 :
    ltS50_boxOk 10 ⟨825, 829, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_119 :
    ltS50_boxOk 10 ⟨829, 833, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_120 :
    ltS50_boxOk 10 ⟨833, 837, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_121 :
    ltS50_boxOk 10 ⟨837, 841, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_122 :
    ltS50_boxOk 10 ⟨841, 845, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_123 :
    ltS50_boxOk 10 ⟨845, 849, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_124 :
    ltS50_boxOk 10 ⟨849, 853, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_125 :
    ltS50_boxOk 10 ⟨853, 857, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_126 :
    ltS50_boxOk 10 ⟨857, 861, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_127 :
    ltS50_boxOk 10 ⟨861, 865, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_128 :
    ltS50_boxOk 10 ⟨865, 869, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_129 :
    ltS50_boxOk 10 ⟨869, 873, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_130 :
    ltS50_boxOk 10 ⟨873, 877, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_131 :
    ltS50_boxOk 10 ⟨877, 881, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_132 :
    ltS50_boxOk 10 ⟨881, 889, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_133 :
    ltS50_boxOk 10 ⟨889, 897, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_134 :
    ltS50_boxOk 10 ⟨897, 905, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_135 :
    ltS50_boxOk 10 ⟨905, 913, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_136 :
    ltS50_boxOk 10 ⟨913, 921, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_137 :
    ltS50_boxOk 10 ⟨921, 929, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_138 :
    ltS50_boxOk 10 ⟨929, 937, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_139 :
    ltS50_boxOk 10 ⟨937, 945, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_140 :
    ltS50_boxOk 10 ⟨945, 953, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_141 :
    ltS50_boxOk 10 ⟨953, 961, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_142 :
    ltS50_boxOk 10 ⟨961, 969, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_143 :
    ltS50_boxOk 10 ⟨969, 977, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_144 :
    ltS50_boxOk 10 ⟨977, 985, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_145 :
    ltS50_boxOk 10 ⟨985, 993, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_146 :
    ltS50_boxOk 10 ⟨993, 1009, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_147 :
    ltS50_boxOk 10 ⟨1009, 1025, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_148 :
    ltS50_boxOk 10 ⟨1025, 1041, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_149 :
    ltS50_boxOk 10 ⟨1041, 1057, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_150 :
    ltS50_boxOk 10 ⟨1057, 1073, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_151 :
    ltS50_boxOk 10 ⟨1073, 1089, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_152 :
    ltS50_boxOk 10 ⟨1089, 1105, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_153 :
    ltS50_boxOk 10 ⟨1105, 1121, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_154 :
    ltS50_boxOk 10 ⟨1121, 1137, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_155 :
    ltS50_boxOk 10 ⟨1137, 1153, 64, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_156 :
    ltS50_boxOk 10 ⟨1153, 1169, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_157 :
    ltS50_boxOk 10 ⟨1169, 1185, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_158 :
    ltS50_boxOk 10 ⟨1185, 1201, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_159 :
    ltS50_boxOk 10 ⟨1201, 1233, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_160 :
    ltS50_boxOk 10 ⟨1233, 1265, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_161 :
    ltS50_boxOk 10 ⟨1265, 1297, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_162 :
    ltS50_boxOk 10 ⟨1297, 1329, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_163 :
    ltS50_boxOk 10 ⟨1329, 1361, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_164 :
    ltS50_boxOk 10 ⟨1361, 1393, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_165 :
    ltS50_boxOk 10 ⟨1393, 1425, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_166 :
    ltS50_boxOk 10 ⟨1425, 1457, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_167 :
    ltS50_boxOk 10 ⟨1457, 1489, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_168 :
    ltS50_boxOk 10 ⟨1489, 1521, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_169 :
    ltS50_boxOk 10 ⟨1521, 1553, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_170 :
    ltS50_boxOk 10 ⟨1553, 1617, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_171 :
    ltS50_boxOk 10 ⟨1617, 1681, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_172 :
    ltS50_boxOk 10 ⟨1681, 1745, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_173 :
    ltS50_boxOk 10 ⟨1745, 1809, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_174 :
    ltS50_boxOk 10 ⟨1809, 1873, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_175 :
    ltS50_boxOk 10 ⟨1873, 1937, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_176 :
    ltS50_boxOk 10 ⟨1937, 2001, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_177 :
    ltS50_boxOk 10 ⟨2001, 2065, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_178 :
    ltS50_boxOk 10 ⟨2065, 2129, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_179 :
    ltS50_boxOk 10 ⟨2129, 2193, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_180 :
    ltS50_boxOk 10 ⟨2193, 2257, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_181 :
    ltS50_boxOk 10 ⟨2257, 2385, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_182 :
    ltS50_boxOk 10 ⟨2385, 2513, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_183 :
    ltS50_boxOk 10 ⟨2513, 2641, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_184 :
    ltS50_boxOk 10 ⟨2641, 2769, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_185 :
    ltS50_boxOk 10 ⟨2769, 2897, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_186 :
    ltS50_boxOk 10 ⟨2897, 3025, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_187 :
    ltS50_boxOk 10 ⟨3025, 3153, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_188 :
    ltS50_boxOk 10 ⟨3153, 3281, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_189 :
    ltS50_boxOk 10 ⟨3281, 3409, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_190 :
    ltS50_boxOk 10 ⟨3409, 3537, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_191 :
    ltS50_boxOk 10 ⟨3537, 3665, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_192 :
    ltS50_boxOk 10 ⟨3665, 3840, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      10 60 1
      741 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      10 60 1
      11 1 (ltS50_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_59 <|
  hr
private theorem ltS50_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      10 60 1
      833 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      10 60 1
      741 64 (ltS50_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_119 <|
  hr
private theorem ltS50_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      10 60 1
      2193 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      10 60 1
      833 64 (ltS50_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_179 <|
  hr
private theorem ltS50_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      10 60 1
      2193 64 ltS50_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp10_192 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS50_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      10 60 1
      11 1 ltS50_sp10_boxes = true :=
  ltS50_sp10_ok_s0 <|
  ltS50_sp10_ok_s1 <|
  ltS50_sp10_ok_s2 <|
  ltS50_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
