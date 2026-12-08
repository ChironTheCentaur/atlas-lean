/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS21Core

/-!
# Single Spin Chunk 1 for `[0.5035, 0.5040] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS21` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS21_sp4_0 :
    ltS21_boxOk 4 ⟨2560, 2561, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_1 :
    ltS21_boxOk 4 ⟨5122, 5123, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_2 :
    ltS21_boxOk 4 ⟨5123, 5124, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_3 :
    ltS21_boxOk 4 ⟨5124, 5125, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_4 :
    ltS21_boxOk 4 ⟨5125, 5126, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_5 :
    ltS21_boxOk 4 ⟨5126, 5127, 1024, 28, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_6 :
    ltS21_boxOk 4 ⟨5127, 5128, 1024, 28, 12, 2⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_7 :
    ltS21_boxOk 4 ⟨5128, 5129, 1024, 28, 12, 2⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_8 :
    ltS21_boxOk 4 ⟨5129, 5130, 1024, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_9 :
    ltS21_boxOk 4 ⟨5130, 5131, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_10 :
    ltS21_boxOk 4 ⟨5131, 5132, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_11 :
    ltS21_boxOk 4 ⟨5132, 5133, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_12 :
    ltS21_boxOk 4 ⟨5133, 5134, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_13 :
    ltS21_boxOk 4 ⟨2567, 2568, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_14 :
    ltS21_boxOk 4 ⟨2568, 2569, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_15 :
    ltS21_boxOk 4 ⟨2569, 2570, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_16 :
    ltS21_boxOk 4 ⟨2570, 2571, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_17 :
    ltS21_boxOk 4 ⟨2571, 2572, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_18 :
    ltS21_boxOk 4 ⟨1286, 1287, 256, 28, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_19 :
    ltS21_boxOk 4 ⟨1287, 1288, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_20 :
    ltS21_boxOk 4 ⟨1288, 1289, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_21 :
    ltS21_boxOk 4 ⟨1289, 1290, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_22 :
    ltS21_boxOk 4 ⟨1290, 1291, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_23 :
    ltS21_boxOk 4 ⟨1291, 1292, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_24 :
    ltS21_boxOk 4 ⟨1292, 1293, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_25 :
    ltS21_boxOk 4 ⟨1293, 1294, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_26 :
    ltS21_boxOk 4 ⟨647, 648, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_27 :
    ltS21_boxOk 4 ⟨648, 649, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_28 :
    ltS21_boxOk 4 ⟨649, 650, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_29 :
    ltS21_boxOk 4 ⟨650, 651, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_30 :
    ltS21_boxOk 4 ⟨651, 652, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_31 :
    ltS21_boxOk 4 ⟨652, 653, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_32 :
    ltS21_boxOk 4 ⟨653, 654, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_33 :
    ltS21_boxOk 4 ⟨654, 655, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_34 :
    ltS21_boxOk 4 ⟨655, 656, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_35 :
    ltS21_boxOk 4 ⟨656, 657, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_36 :
    ltS21_boxOk 4 ⟨657, 658, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_37 :
    ltS21_boxOk 4 ⟨658, 659, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_38 :
    ltS21_boxOk 4 ⟨659, 661, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_39 :
    ltS21_boxOk 4 ⟨661, 663, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_40 :
    ltS21_boxOk 4 ⟨663, 665, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_41 :
    ltS21_boxOk 4 ⟨665, 667, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_42 :
    ltS21_boxOk 4 ⟨667, 669, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_43 :
    ltS21_boxOk 4 ⟨669, 671, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_44 :
    ltS21_boxOk 4 ⟨671, 673, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_45 :
    ltS21_boxOk 4 ⟨673, 675, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_46 :
    ltS21_boxOk 4 ⟨675, 677, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_47 :
    ltS21_boxOk 4 ⟨677, 679, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_48 :
    ltS21_boxOk 4 ⟨679, 681, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_49 :
    ltS21_boxOk 4 ⟨681, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_50 :
    ltS21_boxOk 4 ⟨683, 685, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_51 :
    ltS21_boxOk 4 ⟨685, 687, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_52 :
    ltS21_boxOk 4 ⟨687, 689, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_53 :
    ltS21_boxOk 4 ⟨689, 691, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_54 :
    ltS21_boxOk 4 ⟨691, 693, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_55 :
    ltS21_boxOk 4 ⟨693, 695, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_56 :
    ltS21_boxOk 4 ⟨695, 697, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_57 :
    ltS21_boxOk 4 ⟨697, 699, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_58 :
    ltS21_boxOk 4 ⟨699, 701, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_59 :
    ltS21_boxOk 4 ⟨701, 703, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_60 :
    ltS21_boxOk 4 ⟨703, 705, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_61 :
    ltS21_boxOk 4 ⟨705, 707, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_62 :
    ltS21_boxOk 4 ⟨707, 709, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_63 :
    ltS21_boxOk 4 ⟨709, 713, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_64 :
    ltS21_boxOk 4 ⟨713, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_65 :
    ltS21_boxOk 4 ⟨717, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_66 :
    ltS21_boxOk 4 ⟨721, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_67 :
    ltS21_boxOk 4 ⟨725, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_68 :
    ltS21_boxOk 4 ⟨729, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_69 :
    ltS21_boxOk 4 ⟨733, 737, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_70 :
    ltS21_boxOk 4 ⟨737, 741, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_71 :
    ltS21_boxOk 4 ⟨741, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_72 :
    ltS21_boxOk 4 ⟨745, 749, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_73 :
    ltS21_boxOk 4 ⟨749, 753, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_74 :
    ltS21_boxOk 4 ⟨753, 757, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_75 :
    ltS21_boxOk 4 ⟨757, 761, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_76 :
    ltS21_boxOk 4 ⟨761, 765, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_77 :
    ltS21_boxOk 4 ⟨765, 769, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_78 :
    ltS21_boxOk 4 ⟨769, 773, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_79 :
    ltS21_boxOk 4 ⟨773, 777, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_80 :
    ltS21_boxOk 4 ⟨777, 781, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_81 :
    ltS21_boxOk 4 ⟨781, 785, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_82 :
    ltS21_boxOk 4 ⟨785, 789, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_83 :
    ltS21_boxOk 4 ⟨789, 793, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_84 :
    ltS21_boxOk 4 ⟨793, 797, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_85 :
    ltS21_boxOk 4 ⟨797, 801, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_86 :
    ltS21_boxOk 4 ⟨801, 805, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_87 :
    ltS21_boxOk 4 ⟨805, 809, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_88 :
    ltS21_boxOk 4 ⟨809, 813, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_89 :
    ltS21_boxOk 4 ⟨813, 817, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_90 :
    ltS21_boxOk 4 ⟨817, 821, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_91 :
    ltS21_boxOk 4 ⟨821, 825, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_92 :
    ltS21_boxOk 4 ⟨825, 829, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_93 :
    ltS21_boxOk 4 ⟨829, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_94 :
    ltS21_boxOk 4 ⟨831, 833, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_95 :
    ltS21_boxOk 4 ⟨833, 835, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_96 :
    ltS21_boxOk 4 ⟨835, 837, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_97 :
    ltS21_boxOk 4 ⟨837, 839, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_98 :
    ltS21_boxOk 4 ⟨839, 841, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_99 :
    ltS21_boxOk 4 ⟨841, 843, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_100 :
    ltS21_boxOk 4 ⟨843, 845, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_101 :
    ltS21_boxOk 4 ⟨845, 847, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_102 :
    ltS21_boxOk 4 ⟨847, 849, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_103 :
    ltS21_boxOk 4 ⟨849, 851, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_104 :
    ltS21_boxOk 4 ⟨851, 853, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_105 :
    ltS21_boxOk 4 ⟨853, 855, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_106 :
    ltS21_boxOk 4 ⟨855, 857, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_107 :
    ltS21_boxOk 4 ⟨857, 859, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_108 :
    ltS21_boxOk 4 ⟨859, 861, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_109 :
    ltS21_boxOk 4 ⟨861, 863, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_110 :
    ltS21_boxOk 4 ⟨863, 865, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_111 :
    ltS21_boxOk 4 ⟨865, 867, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_112 :
    ltS21_boxOk 4 ⟨867, 869, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_113 :
    ltS21_boxOk 4 ⟨869, 871, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_114 :
    ltS21_boxOk 4 ⟨871, 873, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_115 :
    ltS21_boxOk 4 ⟨873, 875, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_116 :
    ltS21_boxOk 4 ⟨875, 877, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_117 :
    ltS21_boxOk 4 ⟨877, 879, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_118 :
    ltS21_boxOk 4 ⟨879, 881, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_119 :
    ltS21_boxOk 4 ⟨881, 883, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_120 :
    ltS21_boxOk 4 ⟨883, 885, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_121 :
    ltS21_boxOk 4 ⟨885, 887, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_122 :
    ltS21_boxOk 4 ⟨887, 889, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_123 :
    ltS21_boxOk 4 ⟨889, 891, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_124 :
    ltS21_boxOk 4 ⟨891, 893, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_125 :
    ltS21_boxOk 4 ⟨893, 895, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_126 :
    ltS21_boxOk 4 ⟨895, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_127 :
    ltS21_boxOk 4 ⟨897, 899, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_128 :
    ltS21_boxOk 4 ⟨899, 901, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_129 :
    ltS21_boxOk 4 ⟨901, 903, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_130 :
    ltS21_boxOk 4 ⟨903, 905, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_131 :
    ltS21_boxOk 4 ⟨905, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_132 :
    ltS21_boxOk 4 ⟨907, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_133 :
    ltS21_boxOk 4 ⟨909, 911, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_134 :
    ltS21_boxOk 4 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_135 :
    ltS21_boxOk 4 ⟨912, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_136 :
    ltS21_boxOk 4 ⟨913, 914, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_137 :
    ltS21_boxOk 4 ⟨914, 915, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_138 :
    ltS21_boxOk 4 ⟨915, 916, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_139 :
    ltS21_boxOk 4 ⟨916, 917, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_140 :
    ltS21_boxOk 4 ⟨917, 918, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_141 :
    ltS21_boxOk 4 ⟨918, 919, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_142 :
    ltS21_boxOk 4 ⟨919, 920, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_143 :
    ltS21_boxOk 4 ⟨920, 921, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_144 :
    ltS21_boxOk 4 ⟨921, 922, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_145 :
    ltS21_boxOk 4 ⟨922, 923, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_146 :
    ltS21_boxOk 4 ⟨923, 924, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_147 :
    ltS21_boxOk 4 ⟨924, 925, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_148 :
    ltS21_boxOk 4 ⟨925, 926, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_149 :
    ltS21_boxOk 4 ⟨926, 927, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_150 :
    ltS21_boxOk 4 ⟨927, 928, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_151 :
    ltS21_boxOk 4 ⟨928, 929, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_152 :
    ltS21_boxOk 4 ⟨929, 930, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_153 :
    ltS21_boxOk 4 ⟨930, 931, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_154 :
    ltS21_boxOk 4 ⟨931, 932, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_155 :
    ltS21_boxOk 4 ⟨932, 933, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_156 :
    ltS21_boxOk 4 ⟨933, 934, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_157 :
    ltS21_boxOk 4 ⟨934, 935, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_158 :
    ltS21_boxOk 4 ⟨935, 936, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_159 :
    ltS21_boxOk 4 ⟨936, 937, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_160 :
    ltS21_boxOk 4 ⟨937, 938, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_161 :
    ltS21_boxOk 4 ⟨938, 939, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_162 :
    ltS21_boxOk 4 ⟨939, 940, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_163 :
    ltS21_boxOk 4 ⟨940, 941, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_164 :
    ltS21_boxOk 4 ⟨941, 942, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_165 :
    ltS21_boxOk 4 ⟨942, 943, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_166 :
    ltS21_boxOk 4 ⟨943, 944, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_167 :
    ltS21_boxOk 4 ⟨944, 945, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_168 :
    ltS21_boxOk 4 ⟨945, 946, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_169 :
    ltS21_boxOk 4 ⟨946, 947, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_170 :
    ltS21_boxOk 4 ⟨947, 948, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_171 :
    ltS21_boxOk 4 ⟨948, 949, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_172 :
    ltS21_boxOk 4 ⟨949, 950, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_173 :
    ltS21_boxOk 4 ⟨950, 951, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_174 :
    ltS21_boxOk 4 ⟨951, 952, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_175 :
    ltS21_boxOk 4 ⟨952, 953, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_176 :
    ltS21_boxOk 4 ⟨953, 954, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_177 :
    ltS21_boxOk 4 ⟨954, 955, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_178 :
    ltS21_boxOk 4 ⟨955, 956, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_179 :
    ltS21_boxOk 4 ⟨956, 957, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_180 :
    ltS21_boxOk 4 ⟨957, 958, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_181 :
    ltS21_boxOk 4 ⟨958, 959, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_182 :
    ltS21_boxOk 4 ⟨959, 960, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_183 :
    ltS21_boxOk 4 ⟨960, 961, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_184 :
    ltS21_boxOk 4 ⟨961, 962, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_185 :
    ltS21_boxOk 4 ⟨962, 963, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_186 :
    ltS21_boxOk 4 ⟨963, 964, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_187 :
    ltS21_boxOk 4 ⟨964, 965, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_188 :
    ltS21_boxOk 4 ⟨965, 966, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_189 :
    ltS21_boxOk 4 ⟨966, 967, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_190 :
    ltS21_boxOk 4 ⟨967, 968, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_191 :
    ltS21_boxOk 4 ⟨968, 969, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_192 :
    ltS21_boxOk 4 ⟨969, 970, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_193 :
    ltS21_boxOk 4 ⟨970, 971, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_194 :
    ltS21_boxOk 4 ⟨971, 972, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_195 :
    ltS21_boxOk 4 ⟨972, 973, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_196 :
    ltS21_boxOk 4 ⟨973, 974, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_197 :
    ltS21_boxOk 4 ⟨974, 975, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_198 :
    ltS21_boxOk 4 ⟨975, 976, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_199 :
    ltS21_boxOk 4 ⟨976, 977, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_200 :
    ltS21_boxOk 4 ⟨977, 978, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_201 :
    ltS21_boxOk 4 ⟨978, 979, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_202 :
    ltS21_boxOk 4 ⟨979, 980, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_203 :
    ltS21_boxOk 4 ⟨980, 981, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_204 :
    ltS21_boxOk 4 ⟨981, 982, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_205 :
    ltS21_boxOk 4 ⟨982, 983, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_206 :
    ltS21_boxOk 4 ⟨983, 984, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_207 :
    ltS21_boxOk 4 ⟨984, 985, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_208 :
    ltS21_boxOk 4 ⟨985, 987, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_209 :
    ltS21_boxOk 4 ⟨987, 989, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_210 :
    ltS21_boxOk 4 ⟨989, 991, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_211 :
    ltS21_boxOk 4 ⟨991, 993, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_212 :
    ltS21_boxOk 4 ⟨993, 995, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_213 :
    ltS21_boxOk 4 ⟨995, 997, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_214 :
    ltS21_boxOk 4 ⟨997, 999, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_215 :
    ltS21_boxOk 4 ⟨999, 1001, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_216 :
    ltS21_boxOk 4 ⟨1001, 1003, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_217 :
    ltS21_boxOk 4 ⟨1003, 1005, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_218 :
    ltS21_boxOk 4 ⟨1005, 1007, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_219 :
    ltS21_boxOk 4 ⟨1007, 1009, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_220 :
    ltS21_boxOk 4 ⟨1009, 1011, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_221 :
    ltS21_boxOk 4 ⟨1011, 1013, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_222 :
    ltS21_boxOk 4 ⟨1013, 1015, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_223 :
    ltS21_boxOk 4 ⟨1015, 1017, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_224 :
    ltS21_boxOk 4 ⟨1017, 1019, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_225 :
    ltS21_boxOk 4 ⟨1019, 1021, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_226 :
    ltS21_boxOk 4 ⟨1021, 1023, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_227 :
    ltS21_boxOk 4 ⟨1023, 1025, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_228 :
    ltS21_boxOk 4 ⟨1025, 1027, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_229 :
    ltS21_boxOk 4 ⟨1027, 1029, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_230 :
    ltS21_boxOk 4 ⟨1029, 1031, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_231 :
    ltS21_boxOk 4 ⟨1031, 1033, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_232 :
    ltS21_boxOk 4 ⟨1033, 1035, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_233 :
    ltS21_boxOk 4 ⟨1035, 1037, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_234 :
    ltS21_boxOk 4 ⟨1037, 1039, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_235 :
    ltS21_boxOk 4 ⟨1039, 1041, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_236 :
    ltS21_boxOk 4 ⟨1041, 1043, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_237 :
    ltS21_boxOk 4 ⟨1043, 1045, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_238 :
    ltS21_boxOk 4 ⟨1045, 1047, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_239 :
    ltS21_boxOk 4 ⟨1047, 1049, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_240 :
    ltS21_boxOk 4 ⟨1049, 1051, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_241 :
    ltS21_boxOk 4 ⟨1051, 1053, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_242 :
    ltS21_boxOk 4 ⟨1053, 1055, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_243 :
    ltS21_boxOk 4 ⟨1055, 1057, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_244 :
    ltS21_boxOk 4 ⟨1057, 1059, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_245 :
    ltS21_boxOk 4 ⟨1059, 1061, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_246 :
    ltS21_boxOk 4 ⟨1061, 1063, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_247 :
    ltS21_boxOk 4 ⟨1063, 1065, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_248 :
    ltS21_boxOk 4 ⟨1065, 1067, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_249 :
    ltS21_boxOk 4 ⟨1067, 1069, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_250 :
    ltS21_boxOk 4 ⟨1069, 1071, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_251 :
    ltS21_boxOk 4 ⟨1071, 1073, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_252 :
    ltS21_boxOk 4 ⟨1073, 1075, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_253 :
    ltS21_boxOk 4 ⟨1075, 1077, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_254 :
    ltS21_boxOk 4 ⟨1077, 1081, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_255 :
    ltS21_boxOk 4 ⟨1081, 1085, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_256 :
    ltS21_boxOk 4 ⟨1085, 1089, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_257 :
    ltS21_boxOk 4 ⟨1089, 1093, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_258 :
    ltS21_boxOk 4 ⟨1093, 1097, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_259 :
    ltS21_boxOk 4 ⟨1097, 1101, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_260 :
    ltS21_boxOk 4 ⟨1101, 1105, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_261 :
    ltS21_boxOk 4 ⟨1105, 1109, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_262 :
    ltS21_boxOk 4 ⟨1109, 1113, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_263 :
    ltS21_boxOk 4 ⟨1113, 1117, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_264 :
    ltS21_boxOk 4 ⟨1117, 1121, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_265 :
    ltS21_boxOk 4 ⟨1121, 1125, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_266 :
    ltS21_boxOk 4 ⟨1125, 1129, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_267 :
    ltS21_boxOk 4 ⟨1129, 1133, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_268 :
    ltS21_boxOk 4 ⟨1133, 1137, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_269 :
    ltS21_boxOk 4 ⟨1137, 1141, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_270 :
    ltS21_boxOk 4 ⟨1141, 1145, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_271 :
    ltS21_boxOk 4 ⟨1145, 1149, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_272 :
    ltS21_boxOk 4 ⟨1149, 1153, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_273 :
    ltS21_boxOk 4 ⟨1153, 1157, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_274 :
    ltS21_boxOk 4 ⟨1157, 1161, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_275 :
    ltS21_boxOk 4 ⟨1161, 1165, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_276 :
    ltS21_boxOk 4 ⟨1165, 1169, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_277 :
    ltS21_boxOk 4 ⟨1169, 1173, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_278 :
    ltS21_boxOk 4 ⟨1173, 1177, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_279 :
    ltS21_boxOk 4 ⟨1177, 1181, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_280 :
    ltS21_boxOk 4 ⟨1181, 1185, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_281 :
    ltS21_boxOk 4 ⟨1185, 1189, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_282 :
    ltS21_boxOk 4 ⟨1189, 1193, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_283 :
    ltS21_boxOk 4 ⟨1193, 1197, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_284 :
    ltS21_boxOk 4 ⟨1197, 1201, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_285 :
    ltS21_boxOk 4 ⟨1201, 1205, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_286 :
    ltS21_boxOk 4 ⟨1205, 1209, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_287 :
    ltS21_boxOk 4 ⟨1209, 1213, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_288 :
    ltS21_boxOk 4 ⟨1213, 1217, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_289 :
    ltS21_boxOk 4 ⟨1217, 1221, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_290 :
    ltS21_boxOk 4 ⟨1221, 1225, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_291 :
    ltS21_boxOk 4 ⟨1225, 1229, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_292 :
    ltS21_boxOk 4 ⟨1229, 1233, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_293 :
    ltS21_boxOk 4 ⟨1233, 1237, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_294 :
    ltS21_boxOk 4 ⟨1237, 1241, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_295 :
    ltS21_boxOk 4 ⟨1241, 1245, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_296 :
    ltS21_boxOk 4 ⟨1245, 1249, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_297 :
    ltS21_boxOk 4 ⟨1249, 1253, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_298 :
    ltS21_boxOk 4 ⟨1253, 1257, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_299 :
    ltS21_boxOk 4 ⟨1257, 1261, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_300 :
    ltS21_boxOk 4 ⟨1261, 1265, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_301 :
    ltS21_boxOk 4 ⟨1265, 1269, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_302 :
    ltS21_boxOk 4 ⟨1269, 1273, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_303 :
    ltS21_boxOk 4 ⟨1273, 1277, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_304 :
    ltS21_boxOk 4 ⟨1277, 1281, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_305 :
    ltS21_boxOk 4 ⟨1281, 1285, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_306 :
    ltS21_boxOk 4 ⟨1285, 1289, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_307 :
    ltS21_boxOk 4 ⟨1289, 1293, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_308 :
    ltS21_boxOk 4 ⟨1293, 1297, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_309 :
    ltS21_boxOk 4 ⟨1297, 1301, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_310 :
    ltS21_boxOk 4 ⟨1301, 1305, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_311 :
    ltS21_boxOk 4 ⟨1305, 1309, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_312 :
    ltS21_boxOk 4 ⟨1309, 1313, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_313 :
    ltS21_boxOk 4 ⟨1313, 1317, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_314 :
    ltS21_boxOk 4 ⟨1317, 1321, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_315 :
    ltS21_boxOk 4 ⟨1321, 1325, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_316 :
    ltS21_boxOk 4 ⟨1325, 1329, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_317 :
    ltS21_boxOk 4 ⟨1329, 1333, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_318 :
    ltS21_boxOk 4 ⟨1333, 1337, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_319 :
    ltS21_boxOk 4 ⟨1337, 1341, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_320 :
    ltS21_boxOk 4 ⟨1341, 1345, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_321 :
    ltS21_boxOk 4 ⟨1345, 1349, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_322 :
    ltS21_boxOk 4 ⟨1349, 1353, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_323 :
    ltS21_boxOk 4 ⟨1353, 1357, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_324 :
    ltS21_boxOk 4 ⟨1357, 1361, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_325 :
    ltS21_boxOk 4 ⟨1361, 1365, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_326 :
    ltS21_boxOk 4 ⟨1365, 1369, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_327 :
    ltS21_boxOk 4 ⟨1369, 1373, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_328 :
    ltS21_boxOk 4 ⟨1373, 1377, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_329 :
    ltS21_boxOk 4 ⟨1377, 1381, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_330 :
    ltS21_boxOk 4 ⟨1381, 1385, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_331 :
    ltS21_boxOk 4 ⟨1385, 1389, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_332 :
    ltS21_boxOk 4 ⟨1389, 1393, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_333 :
    ltS21_boxOk 4 ⟨1393, 1397, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_334 :
    ltS21_boxOk 4 ⟨1397, 1401, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_335 :
    ltS21_boxOk 4 ⟨1401, 1405, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_336 :
    ltS21_boxOk 4 ⟨1405, 1409, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_337 :
    ltS21_boxOk 4 ⟨1409, 1413, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_338 :
    ltS21_boxOk 4 ⟨1413, 1417, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_339 :
    ltS21_boxOk 4 ⟨1417, 1421, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_340 :
    ltS21_boxOk 4 ⟨1421, 1425, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_341 :
    ltS21_boxOk 4 ⟨1425, 1429, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_342 :
    ltS21_boxOk 4 ⟨1429, 1433, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_343 :
    ltS21_boxOk 4 ⟨1433, 1437, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_344 :
    ltS21_boxOk 4 ⟨1437, 1441, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_345 :
    ltS21_boxOk 4 ⟨1441, 1445, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_346 :
    ltS21_boxOk 4 ⟨1445, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_347 :
    ltS21_boxOk 4 ⟨1449, 1453, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_348 :
    ltS21_boxOk 4 ⟨1453, 1457, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_349 :
    ltS21_boxOk 4 ⟨1457, 1461, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_350 :
    ltS21_boxOk 4 ⟨1461, 1465, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_351 :
    ltS21_boxOk 4 ⟨1465, 1469, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_352 :
    ltS21_boxOk 4 ⟨1469, 1473, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_353 :
    ltS21_boxOk 4 ⟨1473, 1477, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_354 :
    ltS21_boxOk 4 ⟨1477, 1485, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_355 :
    ltS21_boxOk 4 ⟨1485, 1493, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_356 :
    ltS21_boxOk 4 ⟨1493, 1501, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_357 :
    ltS21_boxOk 4 ⟨1501, 1509, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_358 :
    ltS21_boxOk 4 ⟨1509, 1517, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_359 :
    ltS21_boxOk 4 ⟨1517, 1525, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_360 :
    ltS21_boxOk 4 ⟨1525, 1533, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_361 :
    ltS21_boxOk 4 ⟨1533, 1541, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_362 :
    ltS21_boxOk 4 ⟨1541, 1549, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_363 :
    ltS21_boxOk 4 ⟨1549, 1557, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_364 :
    ltS21_boxOk 4 ⟨1557, 1565, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_365 :
    ltS21_boxOk 4 ⟨1565, 1573, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_366 :
    ltS21_boxOk 4 ⟨1573, 1581, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_367 :
    ltS21_boxOk 4 ⟨1581, 1589, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_368 :
    ltS21_boxOk 4 ⟨1589, 1597, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_369 :
    ltS21_boxOk 4 ⟨1597, 1605, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_370 :
    ltS21_boxOk 4 ⟨1605, 1613, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_371 :
    ltS21_boxOk 4 ⟨1613, 1621, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_372 :
    ltS21_boxOk 4 ⟨1621, 1629, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_373 :
    ltS21_boxOk 4 ⟨1629, 1637, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_374 :
    ltS21_boxOk 4 ⟨1637, 1645, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_375 :
    ltS21_boxOk 4 ⟨1645, 1653, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_376 :
    ltS21_boxOk 4 ⟨1653, 1661, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_377 :
    ltS21_boxOk 4 ⟨1661, 1669, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_378 :
    ltS21_boxOk 4 ⟨1669, 1677, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_379 :
    ltS21_boxOk 4 ⟨1677, 1685, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_380 :
    ltS21_boxOk 4 ⟨1685, 1693, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_381 :
    ltS21_boxOk 4 ⟨1693, 1701, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_382 :
    ltS21_boxOk 4 ⟨1701, 1709, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_383 :
    ltS21_boxOk 4 ⟨1709, 1717, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_384 :
    ltS21_boxOk 4 ⟨1717, 1733, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_385 :
    ltS21_boxOk 4 ⟨1733, 1749, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_386 :
    ltS21_boxOk 4 ⟨1749, 1765, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_387 :
    ltS21_boxOk 4 ⟨1765, 1781, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_388 :
    ltS21_boxOk 4 ⟨1781, 1797, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_389 :
    ltS21_boxOk 4 ⟨1797, 1813, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_390 :
    ltS21_boxOk 4 ⟨1813, 1829, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_391 :
    ltS21_boxOk 4 ⟨1829, 1845, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_392 :
    ltS21_boxOk 4 ⟨1845, 1861, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_393 :
    ltS21_boxOk 4 ⟨1861, 1877, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_394 :
    ltS21_boxOk 4 ⟨1877, 1893, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_395 :
    ltS21_boxOk 4 ⟨1893, 1909, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_396 :
    ltS21_boxOk 4 ⟨1909, 1925, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_397 :
    ltS21_boxOk 4 ⟨1925, 1941, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_398 :
    ltS21_boxOk 4 ⟨1941, 1957, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_399 :
    ltS21_boxOk 4 ⟨1957, 1973, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_400 :
    ltS21_boxOk 4 ⟨1973, 1989, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_401 :
    ltS21_boxOk 4 ⟨1989, 2005, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_402 :
    ltS21_boxOk 4 ⟨2005, 2021, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_403 :
    ltS21_boxOk 4 ⟨2021, 2037, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_404 :
    ltS21_boxOk 4 ⟨2037, 2053, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_405 :
    ltS21_boxOk 4 ⟨2053, 2069, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_406 :
    ltS21_boxOk 4 ⟨2069, 2085, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_407 :
    ltS21_boxOk 4 ⟨2085, 2101, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_408 :
    ltS21_boxOk 4 ⟨2101, 2133, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_409 :
    ltS21_boxOk 4 ⟨2133, 2165, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_410 :
    ltS21_boxOk 4 ⟨2165, 2197, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_411 :
    ltS21_boxOk 4 ⟨2197, 2229, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_412 :
    ltS21_boxOk 4 ⟨2229, 2261, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_413 :
    ltS21_boxOk 4 ⟨2261, 2293, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_414 :
    ltS21_boxOk 4 ⟨2293, 2325, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_415 :
    ltS21_boxOk 4 ⟨2325, 2357, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_416 :
    ltS21_boxOk 4 ⟨2357, 2389, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_417 :
    ltS21_boxOk 4 ⟨2389, 2421, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_418 :
    ltS21_boxOk 4 ⟨2421, 2453, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_419 :
    ltS21_boxOk 4 ⟨2453, 2485, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_420 :
    ltS21_boxOk 4 ⟨2485, 2517, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_421 :
    ltS21_boxOk 4 ⟨2517, 2549, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_422 :
    ltS21_boxOk 4 ⟨2549, 2581, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_423 :
    ltS21_boxOk 4 ⟨2581, 2613, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_424 :
    ltS21_boxOk 4 ⟨2613, 2645, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_425 :
    ltS21_boxOk 4 ⟨2645, 2677, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_426 :
    ltS21_boxOk 4 ⟨2677, 2709, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_427 :
    ltS21_boxOk 4 ⟨2709, 2741, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_428 :
    ltS21_boxOk 4 ⟨2741, 2773, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_429 :
    ltS21_boxOk 4 ⟨2773, 2805, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_430 :
    ltS21_boxOk 4 ⟨2805, 2837, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_431 :
    ltS21_boxOk 4 ⟨2837, 2901, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_432 :
    ltS21_boxOk 4 ⟨2901, 2965, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_433 :
    ltS21_boxOk 4 ⟨2965, 3029, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_434 :
    ltS21_boxOk 4 ⟨3029, 3093, 128, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_435 :
    ltS21_boxOk 4 ⟨3093, 3157, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_436 :
    ltS21_boxOk 4 ⟨3157, 3221, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_437 :
    ltS21_boxOk 4 ⟨3221, 3285, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_438 :
    ltS21_boxOk 4 ⟨3285, 3349, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_439 :
    ltS21_boxOk 4 ⟨3349, 3413, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_440 :
    ltS21_boxOk 4 ⟨3413, 3477, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_441 :
    ltS21_boxOk 4 ⟨3477, 3541, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_442 :
    ltS21_boxOk 4 ⟨3541, 3605, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_443 :
    ltS21_boxOk 4 ⟨3605, 3669, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_444 :
    ltS21_boxOk 4 ⟨3669, 3733, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_445 :
    ltS21_boxOk 4 ⟨3733, 3797, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_446 :
    ltS21_boxOk 4 ⟨3797, 3861, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_447 :
    ltS21_boxOk 4 ⟨3861, 3925, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_448 :
    ltS21_boxOk 4 ⟨3925, 3989, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_449 :
    ltS21_boxOk 4 ⟨3989, 4053, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_450 :
    ltS21_boxOk 4 ⟨4053, 4117, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_451 :
    ltS21_boxOk 4 ⟨4117, 4181, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_452 :
    ltS21_boxOk 4 ⟨4181, 4309, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_453 :
    ltS21_boxOk 4 ⟨4309, 4437, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_454 :
    ltS21_boxOk 4 ⟨4437, 4565, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_455 :
    ltS21_boxOk 4 ⟨4565, 4693, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_456 :
    ltS21_boxOk 4 ⟨4693, 4821, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_457 :
    ltS21_boxOk 4 ⟨4821, 4949, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_458 :
    ltS21_boxOk 4 ⟨4949, 5077, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_459 :
    ltS21_boxOk 4 ⟨5077, 5205, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_460 :
    ltS21_boxOk 4 ⟨5205, 5333, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_461 :
    ltS21_boxOk 4 ⟨5333, 5461, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_462 :
    ltS21_boxOk 4 ⟨5461, 5589, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_463 :
    ltS21_boxOk 4 ⟨5589, 5717, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_464 :
    ltS21_boxOk 4 ⟨5717, 5845, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_465 :
    ltS21_boxOk 4 ⟨5845, 5973, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_466 :
    ltS21_boxOk 4 ⟨5973, 6101, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_467 :
    ltS21_boxOk 4 ⟨6101, 6229, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_468 :
    ltS21_boxOk 4 ⟨6229, 6357, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_469 :
    ltS21_boxOk 4 ⟨6357, 6485, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_470 :
    ltS21_boxOk 4 ⟨6485, 6613, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_471 :
    ltS21_boxOk 4 ⟨6613, 6741, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_472 :
    ltS21_boxOk 4 ⟨6741, 6869, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_473 :
    ltS21_boxOk 4 ⟨6869, 7125, 128, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_474 :
    ltS21_boxOk 4 ⟨7125, 7381, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_475 :
    ltS21_boxOk 4 ⟨14762, 15061, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_476 :
    ltS21_boxOk 4 ⟨15061, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      703 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      5 1 (ltS21_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_59 <|
  hr
private theorem ltS21_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      883 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      703 128 (ltS21_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_119 <|
  hr
private theorem ltS21_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      957 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      883 128 (ltS21_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_179 <|
  hr
private theorem ltS21_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      1049 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      957 128 (ltS21_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_239 <|
  hr
private theorem ltS21_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      1261 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      1049 128 (ltS21_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_299 <|
  hr
private theorem ltS21_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      1525 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      1261 128 (ltS21_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_359 <|
  hr
private theorem ltS21_sp4_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      2485 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      1525 128 (ltS21_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_419 <|
  hr
private theorem ltS21_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      2485 128 ltS21_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp4_476 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS21_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      4 60 1
      5 1 ltS21_sp4_boxes = true :=
  ltS21_sp4_ok_s0 <|
  ltS21_sp4_ok_s1 <|
  ltS21_sp4_ok_s2 <|
  ltS21_sp4_ok_s3 <|
  ltS21_sp4_ok_s4 <|
  ltS21_sp4_ok_s5 <|
  ltS21_sp4_ok_s6 <|
  ltS21_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
