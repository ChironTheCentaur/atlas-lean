/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS21Core

/-!
# Single Spin Chunk 8 for `[0.5035, 0.5040] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..18]` for `ltS21` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS21_sp18_0 :
    ltS21_boxOk 18 ⟨1216, 1217, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_1 :
    ltS21_boxOk 18 ⟨1217, 1218, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_2 :
    ltS21_boxOk 18 ⟨1218, 1219, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_3 :
    ltS21_boxOk 18 ⟨1219, 1220, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_4 :
    ltS21_boxOk 18 ⟨610, 611, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_5 :
    ltS21_boxOk 18 ⟨611, 612, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_6 :
    ltS21_boxOk 18 ⟨612, 613, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_7 :
    ltS21_boxOk 18 ⟨613, 614, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_8 :
    ltS21_boxOk 18 ⟨614, 615, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_9 :
    ltS21_boxOk 18 ⟨615, 616, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_10 :
    ltS21_boxOk 18 ⟨616, 617, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_11 :
    ltS21_boxOk 18 ⟨617, 618, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_12 :
    ltS21_boxOk 18 ⟨618, 619, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_13 :
    ltS21_boxOk 18 ⟨619, 620, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_14 :
    ltS21_boxOk 18 ⟨620, 621, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_15 :
    ltS21_boxOk 18 ⟨621, 622, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_16 :
    ltS21_boxOk 18 ⟨622, 623, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_17 :
    ltS21_boxOk 18 ⟨623, 624, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_18 :
    ltS21_boxOk 18 ⟨624, 625, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_19 :
    ltS21_boxOk 18 ⟨625, 626, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_20 :
    ltS21_boxOk 18 ⟨626, 627, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_21 :
    ltS21_boxOk 18 ⟨627, 629, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_22 :
    ltS21_boxOk 18 ⟨629, 631, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_23 :
    ltS21_boxOk 18 ⟨631, 633, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_24 :
    ltS21_boxOk 18 ⟨633, 635, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_25 :
    ltS21_boxOk 18 ⟨635, 637, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_26 :
    ltS21_boxOk 18 ⟨637, 639, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_27 :
    ltS21_boxOk 18 ⟨639, 641, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_28 :
    ltS21_boxOk 18 ⟨641, 643, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_29 :
    ltS21_boxOk 18 ⟨643, 645, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_30 :
    ltS21_boxOk 18 ⟨645, 647, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_31 :
    ltS21_boxOk 18 ⟨647, 649, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_32 :
    ltS21_boxOk 18 ⟨649, 651, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_33 :
    ltS21_boxOk 18 ⟨651, 653, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_34 :
    ltS21_boxOk 18 ⟨653, 655, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_35 :
    ltS21_boxOk 18 ⟨655, 657, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_36 :
    ltS21_boxOk 18 ⟨657, 659, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_37 :
    ltS21_boxOk 18 ⟨659, 661, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_38 :
    ltS21_boxOk 18 ⟨661, 663, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_39 :
    ltS21_boxOk 18 ⟨663, 665, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_40 :
    ltS21_boxOk 18 ⟨665, 667, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_41 :
    ltS21_boxOk 18 ⟨667, 669, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_42 :
    ltS21_boxOk 18 ⟨669, 671, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_43 :
    ltS21_boxOk 18 ⟨671, 673, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_44 :
    ltS21_boxOk 18 ⟨673, 675, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_45 :
    ltS21_boxOk 18 ⟨675, 677, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_46 :
    ltS21_boxOk 18 ⟨677, 679, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_47 :
    ltS21_boxOk 18 ⟨679, 681, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_48 :
    ltS21_boxOk 18 ⟨681, 683, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_49 :
    ltS21_boxOk 18 ⟨683, 685, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_50 :
    ltS21_boxOk 18 ⟨685, 687, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_51 :
    ltS21_boxOk 18 ⟨687, 689, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_52 :
    ltS21_boxOk 18 ⟨689, 691, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_53 :
    ltS21_boxOk 18 ⟨691, 693, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_54 :
    ltS21_boxOk 18 ⟨693, 695, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_55 :
    ltS21_boxOk 18 ⟨695, 697, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_56 :
    ltS21_boxOk 18 ⟨697, 699, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_57 :
    ltS21_boxOk 18 ⟨699, 701, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_58 :
    ltS21_boxOk 18 ⟨701, 705, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_59 :
    ltS21_boxOk 18 ⟨705, 709, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_60 :
    ltS21_boxOk 18 ⟨709, 713, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_61 :
    ltS21_boxOk 18 ⟨713, 717, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_62 :
    ltS21_boxOk 18 ⟨717, 721, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_63 :
    ltS21_boxOk 18 ⟨721, 725, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_64 :
    ltS21_boxOk 18 ⟨725, 729, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_65 :
    ltS21_boxOk 18 ⟨729, 733, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_66 :
    ltS21_boxOk 18 ⟨733, 737, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_67 :
    ltS21_boxOk 18 ⟨737, 741, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_68 :
    ltS21_boxOk 18 ⟨741, 745, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_69 :
    ltS21_boxOk 18 ⟨745, 749, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_70 :
    ltS21_boxOk 18 ⟨749, 753, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_71 :
    ltS21_boxOk 18 ⟨753, 757, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_72 :
    ltS21_boxOk 18 ⟨757, 761, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_73 :
    ltS21_boxOk 18 ⟨761, 765, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_74 :
    ltS21_boxOk 18 ⟨765, 769, 32, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_75 :
    ltS21_boxOk 18 ⟨769, 773, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_76 :
    ltS21_boxOk 18 ⟨773, 777, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_77 :
    ltS21_boxOk 18 ⟨777, 781, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_78 :
    ltS21_boxOk 18 ⟨781, 785, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_79 :
    ltS21_boxOk 18 ⟨785, 789, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_80 :
    ltS21_boxOk 18 ⟨789, 793, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_81 :
    ltS21_boxOk 18 ⟨793, 797, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_82 :
    ltS21_boxOk 18 ⟨797, 801, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_83 :
    ltS21_boxOk 18 ⟨801, 805, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_84 :
    ltS21_boxOk 18 ⟨805, 809, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_85 :
    ltS21_boxOk 18 ⟨809, 813, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_86 :
    ltS21_boxOk 18 ⟨813, 821, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_87 :
    ltS21_boxOk 18 ⟨821, 829, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_88 :
    ltS21_boxOk 18 ⟨829, 837, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_89 :
    ltS21_boxOk 18 ⟨837, 845, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_90 :
    ltS21_boxOk 18 ⟨845, 853, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_91 :
    ltS21_boxOk 18 ⟨853, 861, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_92 :
    ltS21_boxOk 18 ⟨861, 869, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_93 :
    ltS21_boxOk 18 ⟨869, 877, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_94 :
    ltS21_boxOk 18 ⟨877, 885, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_95 :
    ltS21_boxOk 18 ⟨885, 893, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_96 :
    ltS21_boxOk 18 ⟨893, 901, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_97 :
    ltS21_boxOk 18 ⟨901, 909, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_98 :
    ltS21_boxOk 18 ⟨909, 917, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_99 :
    ltS21_boxOk 18 ⟨917, 925, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_100 :
    ltS21_boxOk 18 ⟨925, 933, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_101 :
    ltS21_boxOk 18 ⟨933, 941, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_102 :
    ltS21_boxOk 18 ⟨941, 949, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_103 :
    ltS21_boxOk 18 ⟨949, 957, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_104 :
    ltS21_boxOk 18 ⟨957, 965, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_105 :
    ltS21_boxOk 18 ⟨965, 973, 32, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_106 :
    ltS21_boxOk 18 ⟨973, 981, 32, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_107 :
    ltS21_boxOk 18 ⟨981, 989, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_108 :
    ltS21_boxOk 18 ⟨989, 997, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_109 :
    ltS21_boxOk 18 ⟨997, 1013, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_110 :
    ltS21_boxOk 18 ⟨1013, 1029, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_111 :
    ltS21_boxOk 18 ⟨1029, 1045, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_112 :
    ltS21_boxOk 18 ⟨1045, 1061, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_113 :
    ltS21_boxOk 18 ⟨1061, 1077, 32, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_114 :
    ltS21_boxOk 18 ⟨1077, 1093, 32, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_115 :
    ltS21_boxOk 18 ⟨1093, 1109, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_116 :
    ltS21_boxOk 18 ⟨1109, 1125, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_117 :
    ltS21_boxOk 18 ⟨1125, 1141, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_118 :
    ltS21_boxOk 18 ⟨1141, 1157, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_119 :
    ltS21_boxOk 18 ⟨1157, 1173, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_120 :
    ltS21_boxOk 18 ⟨1173, 1189, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_121 :
    ltS21_boxOk 18 ⟨1189, 1205, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_122 :
    ltS21_boxOk 18 ⟨1205, 1221, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_123 :
    ltS21_boxOk 18 ⟨1221, 1237, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_124 :
    ltS21_boxOk 18 ⟨1237, 1253, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_125 :
    ltS21_boxOk 18 ⟨1253, 1269, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_126 :
    ltS21_boxOk 18 ⟨1269, 1285, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_127 :
    ltS21_boxOk 18 ⟨1285, 1301, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_128 :
    ltS21_boxOk 18 ⟨1301, 1317, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_129 :
    ltS21_boxOk 18 ⟨1317, 1349, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_130 :
    ltS21_boxOk 18 ⟨1349, 1381, 32, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_131 :
    ltS21_boxOk 18 ⟨1381, 1413, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_132 :
    ltS21_boxOk 18 ⟨1413, 1445, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_133 :
    ltS21_boxOk 18 ⟨1445, 1477, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_134 :
    ltS21_boxOk 18 ⟨1477, 1509, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_135 :
    ltS21_boxOk 18 ⟨1509, 1541, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_136 :
    ltS21_boxOk 18 ⟨1541, 1573, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_137 :
    ltS21_boxOk 18 ⟨1573, 1605, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_138 :
    ltS21_boxOk 18 ⟨1605, 1637, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_139 :
    ltS21_boxOk 18 ⟨1637, 1669, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_140 :
    ltS21_boxOk 18 ⟨1669, 1701, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_141 :
    ltS21_boxOk 18 ⟨1701, 1733, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_142 :
    ltS21_boxOk 18 ⟨1733, 1765, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_143 :
    ltS21_boxOk 18 ⟨1765, 1797, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_144 :
    ltS21_boxOk 18 ⟨1797, 1829, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_145 :
    ltS21_boxOk 18 ⟨1829, 1861, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_146 :
    ltS21_boxOk 18 ⟨1861, 1920, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp18_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      18 60 1
      709 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      18 60 1
      19 1 (ltS21_sp18_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_59 <|
  hr
private theorem ltS21_sp18_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      18 60 1
      1173 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      18 60 1
      709 32 (ltS21_sp18_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_119 <|
  hr
private theorem ltS21_sp18_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      18 60 1
      1173 32 ltS21_sp18_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp18_146 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS21_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      18 60 1
      19 1 ltS21_sp18_boxes = true :=
  ltS21_sp18_ok_s0 <|
  ltS21_sp18_ok_s1 <|
  ltS21_sp18_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
