/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS23Core

/-!
# Single Spin Chunk 1 for `[0.5044, 0.5048] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS23` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS23_sp4_0 :
    ltS23_boxOk 4 ⟨2560, 2561, 512, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_1 :
    ltS23_boxOk 4 ⟨5122, 5123, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_2 :
    ltS23_boxOk 4 ⟨5123, 5124, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_3 :
    ltS23_boxOk 4 ⟨5124, 5125, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_4 :
    ltS23_boxOk 4 ⟨5125, 5126, 1024, 28, 13, 2⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_5 :
    ltS23_boxOk 4 ⟨10252, 10253, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_6 :
    ltS23_boxOk 4 ⟨10253, 10254, 2048, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_7 :
    ltS23_boxOk 4 ⟨10254, 10255, 2048, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_8 :
    ltS23_boxOk 4 ⟨10255, 10256, 2048, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_9 :
    ltS23_boxOk 4 ⟨10256, 10257, 2048, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_10 :
    ltS23_boxOk 4 ⟨10257, 10258, 2048, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_11 :
    ltS23_boxOk 4 ⟨10258, 10259, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_12 :
    ltS23_boxOk 4 ⟨10259, 10260, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_13 :
    ltS23_boxOk 4 ⟨5130, 5131, 1024, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_14 :
    ltS23_boxOk 4 ⟨5131, 5132, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_15 :
    ltS23_boxOk 4 ⟨5132, 5133, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_16 :
    ltS23_boxOk 4 ⟨5133, 5134, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_17 :
    ltS23_boxOk 4 ⟨2567, 2568, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_18 :
    ltS23_boxOk 4 ⟨2568, 2569, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_19 :
    ltS23_boxOk 4 ⟨2569, 2570, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_20 :
    ltS23_boxOk 4 ⟨2570, 2571, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_21 :
    ltS23_boxOk 4 ⟨2571, 2572, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_22 :
    ltS23_boxOk 4 ⟨1286, 1287, 256, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_23 :
    ltS23_boxOk 4 ⟨1287, 1288, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_24 :
    ltS23_boxOk 4 ⟨1288, 1289, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_25 :
    ltS23_boxOk 4 ⟨1289, 1290, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_26 :
    ltS23_boxOk 4 ⟨1290, 1291, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_27 :
    ltS23_boxOk 4 ⟨1291, 1292, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_28 :
    ltS23_boxOk 4 ⟨1292, 1293, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_29 :
    ltS23_boxOk 4 ⟨1293, 1294, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_30 :
    ltS23_boxOk 4 ⟨647, 648, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_31 :
    ltS23_boxOk 4 ⟨648, 649, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_32 :
    ltS23_boxOk 4 ⟨649, 650, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_33 :
    ltS23_boxOk 4 ⟨650, 651, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_34 :
    ltS23_boxOk 4 ⟨651, 652, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_35 :
    ltS23_boxOk 4 ⟨652, 653, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_36 :
    ltS23_boxOk 4 ⟨653, 654, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_37 :
    ltS23_boxOk 4 ⟨654, 655, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_38 :
    ltS23_boxOk 4 ⟨655, 656, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_39 :
    ltS23_boxOk 4 ⟨656, 657, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_40 :
    ltS23_boxOk 4 ⟨657, 658, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_41 :
    ltS23_boxOk 4 ⟨658, 659, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_42 :
    ltS23_boxOk 4 ⟨659, 661, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_43 :
    ltS23_boxOk 4 ⟨661, 663, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_44 :
    ltS23_boxOk 4 ⟨663, 665, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_45 :
    ltS23_boxOk 4 ⟨665, 667, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_46 :
    ltS23_boxOk 4 ⟨667, 669, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_47 :
    ltS23_boxOk 4 ⟨669, 671, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_48 :
    ltS23_boxOk 4 ⟨671, 673, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_49 :
    ltS23_boxOk 4 ⟨673, 675, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_50 :
    ltS23_boxOk 4 ⟨675, 677, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_51 :
    ltS23_boxOk 4 ⟨677, 679, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_52 :
    ltS23_boxOk 4 ⟨679, 681, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_53 :
    ltS23_boxOk 4 ⟨681, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_54 :
    ltS23_boxOk 4 ⟨683, 685, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_55 :
    ltS23_boxOk 4 ⟨685, 687, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_56 :
    ltS23_boxOk 4 ⟨687, 689, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_57 :
    ltS23_boxOk 4 ⟨689, 691, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_58 :
    ltS23_boxOk 4 ⟨691, 693, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_59 :
    ltS23_boxOk 4 ⟨693, 695, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_60 :
    ltS23_boxOk 4 ⟨695, 697, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_61 :
    ltS23_boxOk 4 ⟨697, 699, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_62 :
    ltS23_boxOk 4 ⟨699, 701, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_63 :
    ltS23_boxOk 4 ⟨701, 703, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_64 :
    ltS23_boxOk 4 ⟨703, 705, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_65 :
    ltS23_boxOk 4 ⟨705, 707, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_66 :
    ltS23_boxOk 4 ⟨707, 709, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_67 :
    ltS23_boxOk 4 ⟨709, 713, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_68 :
    ltS23_boxOk 4 ⟨713, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_69 :
    ltS23_boxOk 4 ⟨717, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_70 :
    ltS23_boxOk 4 ⟨721, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_71 :
    ltS23_boxOk 4 ⟨725, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_72 :
    ltS23_boxOk 4 ⟨729, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_73 :
    ltS23_boxOk 4 ⟨733, 737, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_74 :
    ltS23_boxOk 4 ⟨737, 741, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_75 :
    ltS23_boxOk 4 ⟨741, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_76 :
    ltS23_boxOk 4 ⟨745, 749, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_77 :
    ltS23_boxOk 4 ⟨749, 753, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_78 :
    ltS23_boxOk 4 ⟨753, 757, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_79 :
    ltS23_boxOk 4 ⟨757, 761, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_80 :
    ltS23_boxOk 4 ⟨761, 765, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_81 :
    ltS23_boxOk 4 ⟨765, 769, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_82 :
    ltS23_boxOk 4 ⟨769, 773, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_83 :
    ltS23_boxOk 4 ⟨773, 777, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_84 :
    ltS23_boxOk 4 ⟨777, 781, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_85 :
    ltS23_boxOk 4 ⟨781, 785, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_86 :
    ltS23_boxOk 4 ⟨785, 789, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_87 :
    ltS23_boxOk 4 ⟨789, 793, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_88 :
    ltS23_boxOk 4 ⟨793, 797, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_89 :
    ltS23_boxOk 4 ⟨797, 801, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_90 :
    ltS23_boxOk 4 ⟨801, 805, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_91 :
    ltS23_boxOk 4 ⟨805, 809, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_92 :
    ltS23_boxOk 4 ⟨809, 813, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_93 :
    ltS23_boxOk 4 ⟨813, 817, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_94 :
    ltS23_boxOk 4 ⟨817, 821, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_95 :
    ltS23_boxOk 4 ⟨821, 825, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_96 :
    ltS23_boxOk 4 ⟨825, 829, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_97 :
    ltS23_boxOk 4 ⟨829, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_98 :
    ltS23_boxOk 4 ⟨831, 833, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_99 :
    ltS23_boxOk 4 ⟨833, 835, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_100 :
    ltS23_boxOk 4 ⟨835, 837, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_101 :
    ltS23_boxOk 4 ⟨837, 839, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_102 :
    ltS23_boxOk 4 ⟨839, 841, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_103 :
    ltS23_boxOk 4 ⟨841, 843, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_104 :
    ltS23_boxOk 4 ⟨843, 845, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_105 :
    ltS23_boxOk 4 ⟨845, 847, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_106 :
    ltS23_boxOk 4 ⟨847, 849, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_107 :
    ltS23_boxOk 4 ⟨849, 851, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_108 :
    ltS23_boxOk 4 ⟨851, 853, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_109 :
    ltS23_boxOk 4 ⟨853, 855, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_110 :
    ltS23_boxOk 4 ⟨855, 857, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_111 :
    ltS23_boxOk 4 ⟨857, 859, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_112 :
    ltS23_boxOk 4 ⟨859, 861, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_113 :
    ltS23_boxOk 4 ⟨861, 863, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_114 :
    ltS23_boxOk 4 ⟨863, 865, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_115 :
    ltS23_boxOk 4 ⟨865, 867, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_116 :
    ltS23_boxOk 4 ⟨867, 869, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_117 :
    ltS23_boxOk 4 ⟨869, 871, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_118 :
    ltS23_boxOk 4 ⟨871, 873, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_119 :
    ltS23_boxOk 4 ⟨873, 875, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_120 :
    ltS23_boxOk 4 ⟨875, 877, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_121 :
    ltS23_boxOk 4 ⟨877, 879, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_122 :
    ltS23_boxOk 4 ⟨879, 881, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_123 :
    ltS23_boxOk 4 ⟨881, 883, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_124 :
    ltS23_boxOk 4 ⟨883, 885, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_125 :
    ltS23_boxOk 4 ⟨885, 887, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_126 :
    ltS23_boxOk 4 ⟨887, 889, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_127 :
    ltS23_boxOk 4 ⟨889, 891, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_128 :
    ltS23_boxOk 4 ⟨891, 893, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_129 :
    ltS23_boxOk 4 ⟨893, 895, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_130 :
    ltS23_boxOk 4 ⟨895, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_131 :
    ltS23_boxOk 4 ⟨897, 899, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_132 :
    ltS23_boxOk 4 ⟨899, 901, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_133 :
    ltS23_boxOk 4 ⟨901, 903, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_134 :
    ltS23_boxOk 4 ⟨903, 905, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_135 :
    ltS23_boxOk 4 ⟨905, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_136 :
    ltS23_boxOk 4 ⟨907, 909, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_137 :
    ltS23_boxOk 4 ⟨909, 911, 128, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_138 :
    ltS23_boxOk 4 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_139 :
    ltS23_boxOk 4 ⟨912, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_140 :
    ltS23_boxOk 4 ⟨913, 914, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_141 :
    ltS23_boxOk 4 ⟨914, 915, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_142 :
    ltS23_boxOk 4 ⟨915, 916, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_143 :
    ltS23_boxOk 4 ⟨916, 917, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_144 :
    ltS23_boxOk 4 ⟨917, 918, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_145 :
    ltS23_boxOk 4 ⟨918, 919, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_146 :
    ltS23_boxOk 4 ⟨919, 920, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_147 :
    ltS23_boxOk 4 ⟨920, 921, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_148 :
    ltS23_boxOk 4 ⟨921, 922, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_149 :
    ltS23_boxOk 4 ⟨922, 923, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_150 :
    ltS23_boxOk 4 ⟨923, 924, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_151 :
    ltS23_boxOk 4 ⟨924, 925, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_152 :
    ltS23_boxOk 4 ⟨925, 926, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_153 :
    ltS23_boxOk 4 ⟨926, 927, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_154 :
    ltS23_boxOk 4 ⟨927, 928, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_155 :
    ltS23_boxOk 4 ⟨928, 929, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_156 :
    ltS23_boxOk 4 ⟨929, 930, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_157 :
    ltS23_boxOk 4 ⟨930, 931, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_158 :
    ltS23_boxOk 4 ⟨931, 932, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_159 :
    ltS23_boxOk 4 ⟨932, 933, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_160 :
    ltS23_boxOk 4 ⟨933, 934, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_161 :
    ltS23_boxOk 4 ⟨934, 935, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_162 :
    ltS23_boxOk 4 ⟨935, 936, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_163 :
    ltS23_boxOk 4 ⟨936, 937, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_164 :
    ltS23_boxOk 4 ⟨937, 938, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_165 :
    ltS23_boxOk 4 ⟨938, 939, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_166 :
    ltS23_boxOk 4 ⟨939, 940, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_167 :
    ltS23_boxOk 4 ⟨940, 941, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_168 :
    ltS23_boxOk 4 ⟨941, 942, 128, 27, 9, 2⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_169 :
    ltS23_boxOk 4 ⟨1884, 1885, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_170 :
    ltS23_boxOk 4 ⟨1885, 1886, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_171 :
    ltS23_boxOk 4 ⟨1886, 1887, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_172 :
    ltS23_boxOk 4 ⟨1887, 1888, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_173 :
    ltS23_boxOk 4 ⟨1888, 1889, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_174 :
    ltS23_boxOk 4 ⟨1889, 1890, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_175 :
    ltS23_boxOk 4 ⟨1890, 1891, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_176 :
    ltS23_boxOk 4 ⟨1891, 1892, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_177 :
    ltS23_boxOk 4 ⟨1892, 1893, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_178 :
    ltS23_boxOk 4 ⟨1893, 1894, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_179 :
    ltS23_boxOk 4 ⟨1894, 1895, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_180 :
    ltS23_boxOk 4 ⟨1895, 1896, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_181 :
    ltS23_boxOk 4 ⟨1896, 1897, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_182 :
    ltS23_boxOk 4 ⟨1897, 1898, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_183 :
    ltS23_boxOk 4 ⟨1898, 1899, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_184 :
    ltS23_boxOk 4 ⟨1899, 1900, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_185 :
    ltS23_boxOk 4 ⟨1900, 1901, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_186 :
    ltS23_boxOk 4 ⟨1901, 1902, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_187 :
    ltS23_boxOk 4 ⟨1902, 1903, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_188 :
    ltS23_boxOk 4 ⟨1903, 1904, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_189 :
    ltS23_boxOk 4 ⟨1904, 1905, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_190 :
    ltS23_boxOk 4 ⟨1905, 1906, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_191 :
    ltS23_boxOk 4 ⟨1906, 1907, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_192 :
    ltS23_boxOk 4 ⟨1907, 1908, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_193 :
    ltS23_boxOk 4 ⟨954, 955, 128, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_194 :
    ltS23_boxOk 4 ⟨955, 956, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_195 :
    ltS23_boxOk 4 ⟨956, 957, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_196 :
    ltS23_boxOk 4 ⟨957, 958, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_197 :
    ltS23_boxOk 4 ⟨958, 959, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_198 :
    ltS23_boxOk 4 ⟨959, 960, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_199 :
    ltS23_boxOk 4 ⟨960, 961, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_200 :
    ltS23_boxOk 4 ⟨961, 962, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_201 :
    ltS23_boxOk 4 ⟨962, 963, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_202 :
    ltS23_boxOk 4 ⟨963, 964, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_203 :
    ltS23_boxOk 4 ⟨964, 965, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_204 :
    ltS23_boxOk 4 ⟨965, 966, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_205 :
    ltS23_boxOk 4 ⟨966, 967, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_206 :
    ltS23_boxOk 4 ⟨967, 968, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_207 :
    ltS23_boxOk 4 ⟨968, 969, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_208 :
    ltS23_boxOk 4 ⟨969, 970, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_209 :
    ltS23_boxOk 4 ⟨970, 971, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_210 :
    ltS23_boxOk 4 ⟨971, 972, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_211 :
    ltS23_boxOk 4 ⟨972, 973, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_212 :
    ltS23_boxOk 4 ⟨973, 974, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_213 :
    ltS23_boxOk 4 ⟨974, 975, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_214 :
    ltS23_boxOk 4 ⟨975, 976, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_215 :
    ltS23_boxOk 4 ⟨976, 977, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_216 :
    ltS23_boxOk 4 ⟨977, 978, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_217 :
    ltS23_boxOk 4 ⟨978, 979, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_218 :
    ltS23_boxOk 4 ⟨979, 980, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_219 :
    ltS23_boxOk 4 ⟨980, 981, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_220 :
    ltS23_boxOk 4 ⟨981, 982, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_221 :
    ltS23_boxOk 4 ⟨982, 983, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_222 :
    ltS23_boxOk 4 ⟨983, 984, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_223 :
    ltS23_boxOk 4 ⟨984, 985, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_224 :
    ltS23_boxOk 4 ⟨985, 986, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_225 :
    ltS23_boxOk 4 ⟨493, 494, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_226 :
    ltS23_boxOk 4 ⟨494, 495, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_227 :
    ltS23_boxOk 4 ⟨495, 496, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_228 :
    ltS23_boxOk 4 ⟨496, 497, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_229 :
    ltS23_boxOk 4 ⟨497, 498, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_230 :
    ltS23_boxOk 4 ⟨498, 499, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_231 :
    ltS23_boxOk 4 ⟨499, 500, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_232 :
    ltS23_boxOk 4 ⟨500, 501, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_233 :
    ltS23_boxOk 4 ⟨501, 502, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_234 :
    ltS23_boxOk 4 ⟨502, 503, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_235 :
    ltS23_boxOk 4 ⟨503, 504, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_236 :
    ltS23_boxOk 4 ⟨504, 505, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_237 :
    ltS23_boxOk 4 ⟨505, 506, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_238 :
    ltS23_boxOk 4 ⟨506, 507, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_239 :
    ltS23_boxOk 4 ⟨507, 508, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_240 :
    ltS23_boxOk 4 ⟨508, 509, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_241 :
    ltS23_boxOk 4 ⟨509, 510, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_242 :
    ltS23_boxOk 4 ⟨510, 511, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_243 :
    ltS23_boxOk 4 ⟨511, 512, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_244 :
    ltS23_boxOk 4 ⟨512, 513, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_245 :
    ltS23_boxOk 4 ⟨513, 514, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_246 :
    ltS23_boxOk 4 ⟨514, 515, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_247 :
    ltS23_boxOk 4 ⟨515, 516, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_248 :
    ltS23_boxOk 4 ⟨516, 517, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_249 :
    ltS23_boxOk 4 ⟨517, 518, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_250 :
    ltS23_boxOk 4 ⟨518, 519, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_251 :
    ltS23_boxOk 4 ⟨519, 520, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_252 :
    ltS23_boxOk 4 ⟨520, 521, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_253 :
    ltS23_boxOk 4 ⟨521, 522, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_254 :
    ltS23_boxOk 4 ⟨522, 523, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_255 :
    ltS23_boxOk 4 ⟨523, 524, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_256 :
    ltS23_boxOk 4 ⟨524, 525, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_257 :
    ltS23_boxOk 4 ⟨525, 526, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_258 :
    ltS23_boxOk 4 ⟨526, 527, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_259 :
    ltS23_boxOk 4 ⟨527, 528, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_260 :
    ltS23_boxOk 4 ⟨528, 529, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_261 :
    ltS23_boxOk 4 ⟨529, 530, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_262 :
    ltS23_boxOk 4 ⟨530, 531, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_263 :
    ltS23_boxOk 4 ⟨531, 532, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_264 :
    ltS23_boxOk 4 ⟨532, 533, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_265 :
    ltS23_boxOk 4 ⟨533, 534, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_266 :
    ltS23_boxOk 4 ⟨534, 535, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_267 :
    ltS23_boxOk 4 ⟨535, 536, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_268 :
    ltS23_boxOk 4 ⟨536, 537, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_269 :
    ltS23_boxOk 4 ⟨537, 538, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_270 :
    ltS23_boxOk 4 ⟨269, 270, 32, 26, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_271 :
    ltS23_boxOk 4 ⟨270, 271, 32, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_272 :
    ltS23_boxOk 4 ⟨271, 272, 32, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_273 :
    ltS23_boxOk 4 ⟨272, 273, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_274 :
    ltS23_boxOk 4 ⟨273, 274, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_275 :
    ltS23_boxOk 4 ⟨274, 275, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_276 :
    ltS23_boxOk 4 ⟨275, 276, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_277 :
    ltS23_boxOk 4 ⟨276, 277, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_278 :
    ltS23_boxOk 4 ⟨277, 278, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_279 :
    ltS23_boxOk 4 ⟨278, 279, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_280 :
    ltS23_boxOk 4 ⟨279, 280, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_281 :
    ltS23_boxOk 4 ⟨280, 281, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_282 :
    ltS23_boxOk 4 ⟨281, 282, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_283 :
    ltS23_boxOk 4 ⟨282, 283, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_284 :
    ltS23_boxOk 4 ⟨283, 284, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_285 :
    ltS23_boxOk 4 ⟨284, 285, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_286 :
    ltS23_boxOk 4 ⟨285, 286, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_287 :
    ltS23_boxOk 4 ⟨286, 287, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_288 :
    ltS23_boxOk 4 ⟨287, 288, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_289 :
    ltS23_boxOk 4 ⟨288, 289, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_290 :
    ltS23_boxOk 4 ⟨289, 290, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_291 :
    ltS23_boxOk 4 ⟨290, 291, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_292 :
    ltS23_boxOk 4 ⟨291, 292, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_293 :
    ltS23_boxOk 4 ⟨292, 293, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_294 :
    ltS23_boxOk 4 ⟨293, 294, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_295 :
    ltS23_boxOk 4 ⟨294, 295, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_296 :
    ltS23_boxOk 4 ⟨295, 296, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_297 :
    ltS23_boxOk 4 ⟨296, 297, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_298 :
    ltS23_boxOk 4 ⟨297, 298, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_299 :
    ltS23_boxOk 4 ⟨298, 299, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_300 :
    ltS23_boxOk 4 ⟨299, 300, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_301 :
    ltS23_boxOk 4 ⟨300, 301, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_302 :
    ltS23_boxOk 4 ⟨301, 302, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_303 :
    ltS23_boxOk 4 ⟨302, 303, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_304 :
    ltS23_boxOk 4 ⟨303, 304, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_305 :
    ltS23_boxOk 4 ⟨304, 305, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_306 :
    ltS23_boxOk 4 ⟨305, 306, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_307 :
    ltS23_boxOk 4 ⟨306, 307, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_308 :
    ltS23_boxOk 4 ⟨307, 308, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_309 :
    ltS23_boxOk 4 ⟨308, 309, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_310 :
    ltS23_boxOk 4 ⟨309, 310, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_311 :
    ltS23_boxOk 4 ⟨310, 311, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_312 :
    ltS23_boxOk 4 ⟨311, 312, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_313 :
    ltS23_boxOk 4 ⟨312, 313, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_314 :
    ltS23_boxOk 4 ⟨313, 314, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_315 :
    ltS23_boxOk 4 ⟨314, 315, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_316 :
    ltS23_boxOk 4 ⟨315, 316, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_317 :
    ltS23_boxOk 4 ⟨316, 317, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_318 :
    ltS23_boxOk 4 ⟨317, 318, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_319 :
    ltS23_boxOk 4 ⟨318, 319, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_320 :
    ltS23_boxOk 4 ⟨319, 320, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_321 :
    ltS23_boxOk 4 ⟨320, 321, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_322 :
    ltS23_boxOk 4 ⟨321, 322, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_323 :
    ltS23_boxOk 4 ⟨322, 323, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_324 :
    ltS23_boxOk 4 ⟨323, 324, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_325 :
    ltS23_boxOk 4 ⟨324, 325, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_326 :
    ltS23_boxOk 4 ⟨325, 326, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_327 :
    ltS23_boxOk 4 ⟨326, 327, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_328 :
    ltS23_boxOk 4 ⟨327, 328, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_329 :
    ltS23_boxOk 4 ⟨328, 329, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_330 :
    ltS23_boxOk 4 ⟨329, 330, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_331 :
    ltS23_boxOk 4 ⟨330, 331, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_332 :
    ltS23_boxOk 4 ⟨331, 332, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_333 :
    ltS23_boxOk 4 ⟨332, 333, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_334 :
    ltS23_boxOk 4 ⟨333, 334, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_335 :
    ltS23_boxOk 4 ⟨334, 335, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_336 :
    ltS23_boxOk 4 ⟨335, 336, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_337 :
    ltS23_boxOk 4 ⟨336, 337, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_338 :
    ltS23_boxOk 4 ⟨337, 338, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_339 :
    ltS23_boxOk 4 ⟨338, 339, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_340 :
    ltS23_boxOk 4 ⟨339, 340, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_341 :
    ltS23_boxOk 4 ⟨340, 341, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_342 :
    ltS23_boxOk 4 ⟨341, 342, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_343 :
    ltS23_boxOk 4 ⟨342, 343, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_344 :
    ltS23_boxOk 4 ⟨343, 344, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_345 :
    ltS23_boxOk 4 ⟨344, 345, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_346 :
    ltS23_boxOk 4 ⟨345, 346, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_347 :
    ltS23_boxOk 4 ⟨346, 347, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_348 :
    ltS23_boxOk 4 ⟨347, 348, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_349 :
    ltS23_boxOk 4 ⟨348, 349, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_350 :
    ltS23_boxOk 4 ⟨349, 350, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_351 :
    ltS23_boxOk 4 ⟨350, 351, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_352 :
    ltS23_boxOk 4 ⟨351, 352, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_353 :
    ltS23_boxOk 4 ⟨352, 353, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_354 :
    ltS23_boxOk 4 ⟨353, 354, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_355 :
    ltS23_boxOk 4 ⟨354, 355, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_356 :
    ltS23_boxOk 4 ⟨355, 356, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_357 :
    ltS23_boxOk 4 ⟨356, 357, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_358 :
    ltS23_boxOk 4 ⟨357, 358, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_359 :
    ltS23_boxOk 4 ⟨358, 359, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_360 :
    ltS23_boxOk 4 ⟨359, 360, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_361 :
    ltS23_boxOk 4 ⟨360, 361, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_362 :
    ltS23_boxOk 4 ⟨361, 362, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_363 :
    ltS23_boxOk 4 ⟨362, 363, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_364 :
    ltS23_boxOk 4 ⟨363, 364, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_365 :
    ltS23_boxOk 4 ⟨364, 365, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_366 :
    ltS23_boxOk 4 ⟨365, 366, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_367 :
    ltS23_boxOk 4 ⟨366, 367, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_368 :
    ltS23_boxOk 4 ⟨367, 368, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_369 :
    ltS23_boxOk 4 ⟨368, 369, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_370 :
    ltS23_boxOk 4 ⟨369, 371, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_371 :
    ltS23_boxOk 4 ⟨371, 373, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_372 :
    ltS23_boxOk 4 ⟨373, 375, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_373 :
    ltS23_boxOk 4 ⟨375, 377, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_374 :
    ltS23_boxOk 4 ⟨377, 379, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_375 :
    ltS23_boxOk 4 ⟨379, 381, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_376 :
    ltS23_boxOk 4 ⟨381, 383, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_377 :
    ltS23_boxOk 4 ⟨383, 385, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_378 :
    ltS23_boxOk 4 ⟨385, 387, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_379 :
    ltS23_boxOk 4 ⟨387, 389, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_380 :
    ltS23_boxOk 4 ⟨389, 391, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_381 :
    ltS23_boxOk 4 ⟨391, 393, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_382 :
    ltS23_boxOk 4 ⟨393, 395, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_383 :
    ltS23_boxOk 4 ⟨395, 397, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_384 :
    ltS23_boxOk 4 ⟨397, 399, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_385 :
    ltS23_boxOk 4 ⟨399, 401, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_386 :
    ltS23_boxOk 4 ⟨401, 403, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_387 :
    ltS23_boxOk 4 ⟨403, 405, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_388 :
    ltS23_boxOk 4 ⟨405, 407, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_389 :
    ltS23_boxOk 4 ⟨407, 409, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_390 :
    ltS23_boxOk 4 ⟨409, 411, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_391 :
    ltS23_boxOk 4 ⟨411, 413, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_392 :
    ltS23_boxOk 4 ⟨413, 415, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_393 :
    ltS23_boxOk 4 ⟨415, 417, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_394 :
    ltS23_boxOk 4 ⟨417, 419, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_395 :
    ltS23_boxOk 4 ⟨419, 421, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_396 :
    ltS23_boxOk 4 ⟨421, 423, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_397 :
    ltS23_boxOk 4 ⟨423, 425, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_398 :
    ltS23_boxOk 4 ⟨425, 427, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_399 :
    ltS23_boxOk 4 ⟨427, 429, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_400 :
    ltS23_boxOk 4 ⟨429, 433, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_401 :
    ltS23_boxOk 4 ⟨433, 437, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_402 :
    ltS23_boxOk 4 ⟨437, 441, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_403 :
    ltS23_boxOk 4 ⟨441, 445, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_404 :
    ltS23_boxOk 4 ⟨445, 449, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_405 :
    ltS23_boxOk 4 ⟨449, 453, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_406 :
    ltS23_boxOk 4 ⟨453, 457, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_407 :
    ltS23_boxOk 4 ⟨457, 461, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_408 :
    ltS23_boxOk 4 ⟨461, 465, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_409 :
    ltS23_boxOk 4 ⟨465, 469, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_410 :
    ltS23_boxOk 4 ⟨469, 473, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_411 :
    ltS23_boxOk 4 ⟨473, 477, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_412 :
    ltS23_boxOk 4 ⟨477, 481, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_413 :
    ltS23_boxOk 4 ⟨481, 485, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_414 :
    ltS23_boxOk 4 ⟨485, 489, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_415 :
    ltS23_boxOk 4 ⟨489, 493, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_416 :
    ltS23_boxOk 4 ⟨493, 497, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_417 :
    ltS23_boxOk 4 ⟨497, 501, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_418 :
    ltS23_boxOk 4 ⟨501, 505, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_419 :
    ltS23_boxOk 4 ⟨505, 509, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_420 :
    ltS23_boxOk 4 ⟨509, 513, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_421 :
    ltS23_boxOk 4 ⟨513, 517, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_422 :
    ltS23_boxOk 4 ⟨517, 521, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_423 :
    ltS23_boxOk 4 ⟨521, 525, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_424 :
    ltS23_boxOk 4 ⟨525, 529, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_425 :
    ltS23_boxOk 4 ⟨529, 537, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_426 :
    ltS23_boxOk 4 ⟨537, 545, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_427 :
    ltS23_boxOk 4 ⟨545, 553, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_428 :
    ltS23_boxOk 4 ⟨553, 561, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_429 :
    ltS23_boxOk 4 ⟨561, 569, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_430 :
    ltS23_boxOk 4 ⟨569, 577, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_431 :
    ltS23_boxOk 4 ⟨577, 585, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_432 :
    ltS23_boxOk 4 ⟨585, 593, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_433 :
    ltS23_boxOk 4 ⟨593, 601, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_434 :
    ltS23_boxOk 4 ⟨601, 609, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_435 :
    ltS23_boxOk 4 ⟨609, 617, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_436 :
    ltS23_boxOk 4 ⟨617, 625, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_437 :
    ltS23_boxOk 4 ⟨625, 633, 32, 21, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_438 :
    ltS23_boxOk 4 ⟨633, 641, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_439 :
    ltS23_boxOk 4 ⟨641, 649, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_440 :
    ltS23_boxOk 4 ⟨649, 657, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_441 :
    ltS23_boxOk 4 ⟨657, 665, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_442 :
    ltS23_boxOk 4 ⟨665, 673, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_443 :
    ltS23_boxOk 4 ⟨673, 681, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_444 :
    ltS23_boxOk 4 ⟨681, 689, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_445 :
    ltS23_boxOk 4 ⟨689, 697, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_446 :
    ltS23_boxOk 4 ⟨697, 705, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_447 :
    ltS23_boxOk 4 ⟨705, 721, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_448 :
    ltS23_boxOk 4 ⟨721, 737, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_449 :
    ltS23_boxOk 4 ⟨737, 753, 32, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_450 :
    ltS23_boxOk 4 ⟨753, 769, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_451 :
    ltS23_boxOk 4 ⟨769, 785, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_452 :
    ltS23_boxOk 4 ⟨785, 801, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_453 :
    ltS23_boxOk 4 ⟨801, 817, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_454 :
    ltS23_boxOk 4 ⟨817, 833, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_455 :
    ltS23_boxOk 4 ⟨833, 849, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_456 :
    ltS23_boxOk 4 ⟨849, 865, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_457 :
    ltS23_boxOk 4 ⟨865, 881, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_458 :
    ltS23_boxOk 4 ⟨881, 897, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_459 :
    ltS23_boxOk 4 ⟨897, 913, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_460 :
    ltS23_boxOk 4 ⟨913, 929, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_461 :
    ltS23_boxOk 4 ⟨929, 945, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_462 :
    ltS23_boxOk 4 ⟨945, 961, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_463 :
    ltS23_boxOk 4 ⟨961, 977, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_464 :
    ltS23_boxOk 4 ⟨977, 993, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_465 :
    ltS23_boxOk 4 ⟨993, 1009, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_466 :
    ltS23_boxOk 4 ⟨1009, 1025, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_467 :
    ltS23_boxOk 4 ⟨1025, 1041, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_468 :
    ltS23_boxOk 4 ⟨1041, 1057, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_469 :
    ltS23_boxOk 4 ⟨1057, 1089, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_470 :
    ltS23_boxOk 4 ⟨1089, 1121, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_471 :
    ltS23_boxOk 4 ⟨1121, 1153, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_472 :
    ltS23_boxOk 4 ⟨1153, 1185, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_473 :
    ltS23_boxOk 4 ⟨1185, 1217, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_474 :
    ltS23_boxOk 4 ⟨1217, 1249, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_475 :
    ltS23_boxOk 4 ⟨1249, 1281, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_476 :
    ltS23_boxOk 4 ⟨1281, 1313, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_477 :
    ltS23_boxOk 4 ⟨1313, 1345, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_478 :
    ltS23_boxOk 4 ⟨1345, 1377, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_479 :
    ltS23_boxOk 4 ⟨1377, 1409, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_480 :
    ltS23_boxOk 4 ⟨1409, 1441, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_481 :
    ltS23_boxOk 4 ⟨1441, 1473, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_482 :
    ltS23_boxOk 4 ⟨1473, 1505, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_483 :
    ltS23_boxOk 4 ⟨1505, 1537, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_484 :
    ltS23_boxOk 4 ⟨1537, 1569, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_485 :
    ltS23_boxOk 4 ⟨1569, 1601, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_486 :
    ltS23_boxOk 4 ⟨1601, 1633, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_487 :
    ltS23_boxOk 4 ⟨1633, 1665, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_488 :
    ltS23_boxOk 4 ⟨1665, 1697, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_489 :
    ltS23_boxOk 4 ⟨1697, 1729, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_490 :
    ltS23_boxOk 4 ⟨1729, 1793, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_491 :
    ltS23_boxOk 4 ⟨3586, 3713, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_492 :
    ltS23_boxOk 4 ⟨3713, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      695 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      5 1 (ltS23_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_59 <|
  hr
private theorem ltS23_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      875 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      695 128 (ltS23_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_119 <|
  hr
private theorem ltS23_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      1895 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      875 128 (ltS23_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_179 <|
  hr
private theorem ltS23_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      508 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      1895 256 (ltS23_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_239 <|
  hr
private theorem ltS23_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      299 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      508 64 (ltS23_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_299 <|
  hr
private theorem ltS23_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      359 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      299 32 (ltS23_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_359 <|
  hr
private theorem ltS23_sp4_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      509 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      359 32 (ltS23_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_419 <|
  hr
private theorem ltS23_sp4_ok_s7 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      1409 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      509 32 (ltS23_sp4_boxes_c7 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_476 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_477 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_478 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_479 <|
  hr
private theorem ltS23_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      1409 32 ltS23_sp4_boxes_c8 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_480 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_481 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_482 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_483 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_484 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_485 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_486 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_487 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_488 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_489 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_490 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_491 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp4_492 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS23_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      4 60 1
      5 1 ltS23_sp4_boxes = true :=
  ltS23_sp4_ok_s0 <|
  ltS23_sp4_ok_s1 <|
  ltS23_sp4_ok_s2 <|
  ltS23_sp4_ok_s3 <|
  ltS23_sp4_ok_s4 <|
  ltS23_sp4_ok_s5 <|
  ltS23_sp4_ok_s6 <|
  ltS23_sp4_ok_s7 <|
  ltS23_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
