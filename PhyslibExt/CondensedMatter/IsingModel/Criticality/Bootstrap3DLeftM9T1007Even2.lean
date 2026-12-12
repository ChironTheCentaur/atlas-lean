/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1007Core

/-!
# Mixed Even Chunk 2 for `[0.516,0.517]x[1.4035,1.404]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t10_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_07_ev4_0 :
    m9t10_07_evBoxOk 4 ⟨640, 641, 128, 22, 10, 2⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_1 :
    m9t10_07_evBoxOk 4 ⟨641, 643, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_2 :
    m9t10_07_evBoxOk 4 ⟨643, 647, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_3 :
    m9t10_07_evBoxOk 4 ⟨647, 651, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_4 :
    m9t10_07_evBoxOk 4 ⟨651, 655, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_5 :
    m9t10_07_evBoxOk 4 ⟨655, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_6 :
    m9t10_07_evBoxOk 4 ⟨659, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_7 :
    m9t10_07_evBoxOk 4 ⟨663, 665, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_8 :
    m9t10_07_evBoxOk 4 ⟨665, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_9 :
    m9t10_07_evBoxOk 4 ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_10 :
    m9t10_07_evBoxOk 4 ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_11 :
    m9t10_07_evBoxOk 4 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_12 :
    m9t10_07_evBoxOk 4 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_13 :
    m9t10_07_evBoxOk 4 ⟨675, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_14 :
    m9t10_07_evBoxOk 4 ⟨677, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_15 :
    m9t10_07_evBoxOk 4 ⟨679, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_16 :
    m9t10_07_evBoxOk 4 ⟨681, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_17 :
    m9t10_07_evBoxOk 4 ⟨683, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_18 :
    m9t10_07_evBoxOk 4 ⟨685, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_19 :
    m9t10_07_evBoxOk 4 ⟨687, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_20 :
    m9t10_07_evBoxOk 4 ⟨689, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_21 :
    m9t10_07_evBoxOk 4 ⟨691, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_22 :
    m9t10_07_evBoxOk 4 ⟨693, 695, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_23 :
    m9t10_07_evBoxOk 4 ⟨695, 697, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_24 :
    m9t10_07_evBoxOk 4 ⟨697, 701, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_25 :
    m9t10_07_evBoxOk 4 ⟨701, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_26 :
    m9t10_07_evBoxOk 4 ⟨705, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_27 :
    m9t10_07_evBoxOk 4 ⟨709, 713, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_28 :
    m9t10_07_evBoxOk 4 ⟨713, 717, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_29 :
    m9t10_07_evBoxOk 4 ⟨717, 721, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_30 :
    m9t10_07_evBoxOk 4 ⟨721, 725, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_31 :
    m9t10_07_evBoxOk 4 ⟨725, 729, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_32 :
    m9t10_07_evBoxOk 4 ⟨729, 733, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_33 :
    m9t10_07_evBoxOk 4 ⟨733, 737, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_34 :
    m9t10_07_evBoxOk 4 ⟨737, 741, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_35 :
    m9t10_07_evBoxOk 4 ⟨741, 745, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_36 :
    m9t10_07_evBoxOk 4 ⟨745, 749, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_37 :
    m9t10_07_evBoxOk 4 ⟨749, 753, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_38 :
    m9t10_07_evBoxOk 4 ⟨753, 757, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_39 :
    m9t10_07_evBoxOk 4 ⟨757, 761, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_40 :
    m9t10_07_evBoxOk 4 ⟨761, 765, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_41 :
    m9t10_07_evBoxOk 4 ⟨765, 769, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_42 :
    m9t10_07_evBoxOk 4 ⟨769, 773, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_43 :
    m9t10_07_evBoxOk 4 ⟨773, 777, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_44 :
    m9t10_07_evBoxOk 4 ⟨777, 781, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_45 :
    m9t10_07_evBoxOk 4 ⟨781, 785, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_46 :
    m9t10_07_evBoxOk 4 ⟨785, 789, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_47 :
    m9t10_07_evBoxOk 4 ⟨789, 793, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_48 :
    m9t10_07_evBoxOk 4 ⟨793, 797, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_49 :
    m9t10_07_evBoxOk 4 ⟨797, 801, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_50 :
    m9t10_07_evBoxOk 4 ⟨801, 805, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_51 :
    m9t10_07_evBoxOk 4 ⟨805, 809, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_52 :
    m9t10_07_evBoxOk 4 ⟨809, 813, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_53 :
    m9t10_07_evBoxOk 4 ⟨813, 817, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_54 :
    m9t10_07_evBoxOk 4 ⟨817, 821, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_55 :
    m9t10_07_evBoxOk 4 ⟨821, 825, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_56 :
    m9t10_07_evBoxOk 4 ⟨825, 829, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_57 :
    m9t10_07_evBoxOk 4 ⟨829, 833, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_58 :
    m9t10_07_evBoxOk 4 ⟨833, 837, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_59 :
    m9t10_07_evBoxOk 4 ⟨837, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_60 :
    m9t10_07_evBoxOk 4 ⟨841, 843, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_61 :
    m9t10_07_evBoxOk 4 ⟨843, 845, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_62 :
    m9t10_07_evBoxOk 4 ⟨845, 847, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_63 :
    m9t10_07_evBoxOk 4 ⟨847, 849, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_64 :
    m9t10_07_evBoxOk 4 ⟨849, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_65 :
    m9t10_07_evBoxOk 4 ⟨851, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_66 :
    m9t10_07_evBoxOk 4 ⟨853, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_67 :
    m9t10_07_evBoxOk 4 ⟨855, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_68 :
    m9t10_07_evBoxOk 4 ⟨857, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_69 :
    m9t10_07_evBoxOk 4 ⟨859, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_70 :
    m9t10_07_evBoxOk 4 ⟨861, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_71 :
    m9t10_07_evBoxOk 4 ⟨863, 865, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_72 :
    m9t10_07_evBoxOk 4 ⟨865, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_73 :
    m9t10_07_evBoxOk 4 ⟨867, 869, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_74 :
    m9t10_07_evBoxOk 4 ⟨869, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_75 :
    m9t10_07_evBoxOk 4 ⟨871, 873, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_76 :
    m9t10_07_evBoxOk 4 ⟨873, 875, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_77 :
    m9t10_07_evBoxOk 4 ⟨875, 877, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_78 :
    m9t10_07_evBoxOk 4 ⟨877, 879, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_79 :
    m9t10_07_evBoxOk 4 ⟨879, 880, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_80 :
    m9t10_07_evBoxOk 4 ⟨880, 881, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_81 :
    m9t10_07_evBoxOk 4 ⟨881, 882, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_82 :
    m9t10_07_evBoxOk 4 ⟨882, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_83 :
    m9t10_07_evBoxOk 4 ⟨883, 884, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_84 :
    m9t10_07_evBoxOk 4 ⟨884, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_85 :
    m9t10_07_evBoxOk 4 ⟨885, 886, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_86 :
    m9t10_07_evBoxOk 4 ⟨886, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_87 :
    m9t10_07_evBoxOk 4 ⟨887, 888, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_88 :
    m9t10_07_evBoxOk 4 ⟨888, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_89 :
    m9t10_07_evBoxOk 4 ⟨889, 890, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_90 :
    m9t10_07_evBoxOk 4 ⟨890, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_91 :
    m9t10_07_evBoxOk 4 ⟨891, 892, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_92 :
    m9t10_07_evBoxOk 4 ⟨892, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_93 :
    m9t10_07_evBoxOk 4 ⟨893, 894, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_94 :
    m9t10_07_evBoxOk 4 ⟨894, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_95 :
    m9t10_07_evBoxOk 4 ⟨895, 896, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_96 :
    m9t10_07_evBoxOk 4 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_97 :
    m9t10_07_evBoxOk 4 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_98 :
    m9t10_07_evBoxOk 4 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_99 :
    m9t10_07_evBoxOk 4 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_100 :
    m9t10_07_evBoxOk 4 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_101 :
    m9t10_07_evBoxOk 4 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_102 :
    m9t10_07_evBoxOk 4 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_103 :
    m9t10_07_evBoxOk 4 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_104 :
    m9t10_07_evBoxOk 4 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_105 :
    m9t10_07_evBoxOk 4 ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_106 :
    m9t10_07_evBoxOk 4 ⟨906, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_107 :
    m9t10_07_evBoxOk 4 ⟨907, 908, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_108 :
    m9t10_07_evBoxOk 4 ⟨908, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_109 :
    m9t10_07_evBoxOk 4 ⟨909, 910, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_110 :
    m9t10_07_evBoxOk 4 ⟨910, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_111 :
    m9t10_07_evBoxOk 4 ⟨911, 912, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_112 :
    m9t10_07_evBoxOk 4 ⟨912, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_113 :
    m9t10_07_evBoxOk 4 ⟨913, 914, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_114 :
    m9t10_07_evBoxOk 4 ⟨914, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_115 :
    m9t10_07_evBoxOk 4 ⟨915, 916, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_116 :
    m9t10_07_evBoxOk 4 ⟨916, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_117 :
    m9t10_07_evBoxOk 4 ⟨917, 918, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_118 :
    m9t10_07_evBoxOk 4 ⟨459, 460, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_119 :
    m9t10_07_evBoxOk 4 ⟨460, 461, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_120 :
    m9t10_07_evBoxOk 4 ⟨461, 462, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_121 :
    m9t10_07_evBoxOk 4 ⟨462, 463, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_122 :
    m9t10_07_evBoxOk 4 ⟨463, 464, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_123 :
    m9t10_07_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_124 :
    m9t10_07_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_125 :
    m9t10_07_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_126 :
    m9t10_07_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_127 :
    m9t10_07_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_128 :
    m9t10_07_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_129 :
    m9t10_07_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_130 :
    m9t10_07_evBoxOk 4 ⟨471, 472, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_131 :
    m9t10_07_evBoxOk 4 ⟨472, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_132 :
    m9t10_07_evBoxOk 4 ⟨473, 474, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_133 :
    m9t10_07_evBoxOk 4 ⟨474, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_134 :
    m9t10_07_evBoxOk 4 ⟨475, 476, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_135 :
    m9t10_07_evBoxOk 4 ⟨476, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_136 :
    m9t10_07_evBoxOk 4 ⟨477, 478, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_137 :
    m9t10_07_evBoxOk 4 ⟨478, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_138 :
    m9t10_07_evBoxOk 4 ⟨479, 480, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_139 :
    m9t10_07_evBoxOk 4 ⟨480, 481, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_140 :
    m9t10_07_evBoxOk 4 ⟨481, 482, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_141 :
    m9t10_07_evBoxOk 4 ⟨482, 483, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_142 :
    m9t10_07_evBoxOk 4 ⟨483, 484, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_143 :
    m9t10_07_evBoxOk 4 ⟨484, 485, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_144 :
    m9t10_07_evBoxOk 4 ⟨485, 486, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_145 :
    m9t10_07_evBoxOk 4 ⟨486, 487, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_146 :
    m9t10_07_evBoxOk 4 ⟨487, 488, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_147 :
    m9t10_07_evBoxOk 4 ⟨488, 489, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_148 :
    m9t10_07_evBoxOk 4 ⟨489, 490, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_149 :
    m9t10_07_evBoxOk 4 ⟨490, 491, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_150 :
    m9t10_07_evBoxOk 4 ⟨491, 492, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_151 :
    m9t10_07_evBoxOk 4 ⟨492, 493, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_152 :
    m9t10_07_evBoxOk 4 ⟨493, 494, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_153 :
    m9t10_07_evBoxOk 4 ⟨494, 495, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_154 :
    m9t10_07_evBoxOk 4 ⟨495, 496, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_155 :
    m9t10_07_evBoxOk 4 ⟨496, 497, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_156 :
    m9t10_07_evBoxOk 4 ⟨497, 498, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_157 :
    m9t10_07_evBoxOk 4 ⟨498, 499, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_158 :
    m9t10_07_evBoxOk 4 ⟨499, 500, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_159 :
    m9t10_07_evBoxOk 4 ⟨500, 501, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_160 :
    m9t10_07_evBoxOk 4 ⟨501, 502, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_161 :
    m9t10_07_evBoxOk 4 ⟨502, 503, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_162 :
    m9t10_07_evBoxOk 4 ⟨503, 504, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_163 :
    m9t10_07_evBoxOk 4 ⟨504, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_164 :
    m9t10_07_evBoxOk 4 ⟨505, 506, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_165 :
    m9t10_07_evBoxOk 4 ⟨506, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_166 :
    m9t10_07_evBoxOk 4 ⟨507, 508, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_167 :
    m9t10_07_evBoxOk 4 ⟨508, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_168 :
    m9t10_07_evBoxOk 4 ⟨509, 510, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_169 :
    m9t10_07_evBoxOk 4 ⟨510, 511, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_170 :
    m9t10_07_evBoxOk 4 ⟨511, 512, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_171 :
    m9t10_07_evBoxOk 4 ⟨512, 513, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_172 :
    m9t10_07_evBoxOk 4 ⟨513, 514, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_173 :
    m9t10_07_evBoxOk 4 ⟨514, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_174 :
    m9t10_07_evBoxOk 4 ⟨515, 516, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_175 :
    m9t10_07_evBoxOk 4 ⟨516, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_176 :
    m9t10_07_evBoxOk 4 ⟨517, 518, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_177 :
    m9t10_07_evBoxOk 4 ⟨518, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_178 :
    m9t10_07_evBoxOk 4 ⟨519, 520, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_179 :
    m9t10_07_evBoxOk 4 ⟨520, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_180 :
    m9t10_07_evBoxOk 4 ⟨521, 522, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_181 :
    m9t10_07_evBoxOk 4 ⟨522, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_182 :
    m9t10_07_evBoxOk 4 ⟨523, 524, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_183 :
    m9t10_07_evBoxOk 4 ⟨524, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_184 :
    m9t10_07_evBoxOk 4 ⟨525, 526, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_185 :
    m9t10_07_evBoxOk 4 ⟨526, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_186 :
    m9t10_07_evBoxOk 4 ⟨527, 528, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_187 :
    m9t10_07_evBoxOk 4 ⟨528, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_188 :
    m9t10_07_evBoxOk 4 ⟨529, 530, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_189 :
    m9t10_07_evBoxOk 4 ⟨265, 266, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_190 :
    m9t10_07_evBoxOk 4 ⟨266, 267, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_191 :
    m9t10_07_evBoxOk 4 ⟨267, 268, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_192 :
    m9t10_07_evBoxOk 4 ⟨268, 269, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_193 :
    m9t10_07_evBoxOk 4 ⟨269, 270, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_194 :
    m9t10_07_evBoxOk 4 ⟨270, 271, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_195 :
    m9t10_07_evBoxOk 4 ⟨271, 272, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_196 :
    m9t10_07_evBoxOk 4 ⟨272, 273, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_197 :
    m9t10_07_evBoxOk 4 ⟨273, 274, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_198 :
    m9t10_07_evBoxOk 4 ⟨274, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_199 :
    m9t10_07_evBoxOk 4 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_200 :
    m9t10_07_evBoxOk 4 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_201 :
    m9t10_07_evBoxOk 4 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_202 :
    m9t10_07_evBoxOk 4 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_203 :
    m9t10_07_evBoxOk 4 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_204 :
    m9t10_07_evBoxOk 4 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_205 :
    m9t10_07_evBoxOk 4 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_206 :
    m9t10_07_evBoxOk 4 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_207 :
    m9t10_07_evBoxOk 4 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_208 :
    m9t10_07_evBoxOk 4 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_209 :
    m9t10_07_evBoxOk 4 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_210 :
    m9t10_07_evBoxOk 4 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_211 :
    m9t10_07_evBoxOk 4 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_212 :
    m9t10_07_evBoxOk 4 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_213 :
    m9t10_07_evBoxOk 4 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_214 :
    m9t10_07_evBoxOk 4 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_215 :
    m9t10_07_evBoxOk 4 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_216 :
    m9t10_07_evBoxOk 4 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_217 :
    m9t10_07_evBoxOk 4 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_218 :
    m9t10_07_evBoxOk 4 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_219 :
    m9t10_07_evBoxOk 4 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_220 :
    m9t10_07_evBoxOk 4 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_221 :
    m9t10_07_evBoxOk 4 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_222 :
    m9t10_07_evBoxOk 4 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_223 :
    m9t10_07_evBoxOk 4 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_224 :
    m9t10_07_evBoxOk 4 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_225 :
    m9t10_07_evBoxOk 4 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_226 :
    m9t10_07_evBoxOk 4 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_227 :
    m9t10_07_evBoxOk 4 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_228 :
    m9t10_07_evBoxOk 4 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_229 :
    m9t10_07_evBoxOk 4 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_230 :
    m9t10_07_evBoxOk 4 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_231 :
    m9t10_07_evBoxOk 4 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_232 :
    m9t10_07_evBoxOk 4 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_233 :
    m9t10_07_evBoxOk 4 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_234 :
    m9t10_07_evBoxOk 4 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_235 :
    m9t10_07_evBoxOk 4 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_236 :
    m9t10_07_evBoxOk 4 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_237 :
    m9t10_07_evBoxOk 4 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_238 :
    m9t10_07_evBoxOk 4 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_239 :
    m9t10_07_evBoxOk 4 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_240 :
    m9t10_07_evBoxOk 4 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_241 :
    m9t10_07_evBoxOk 4 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_242 :
    m9t10_07_evBoxOk 4 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_243 :
    m9t10_07_evBoxOk 4 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_244 :
    m9t10_07_evBoxOk 4 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_245 :
    m9t10_07_evBoxOk 4 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_246 :
    m9t10_07_evBoxOk 4 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_247 :
    m9t10_07_evBoxOk 4 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_248 :
    m9t10_07_evBoxOk 4 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_249 :
    m9t10_07_evBoxOk 4 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_250 :
    m9t10_07_evBoxOk 4 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_251 :
    m9t10_07_evBoxOk 4 ⟨327, 328, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_252 :
    m9t10_07_evBoxOk 4 ⟨328, 329, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_253 :
    m9t10_07_evBoxOk 4 ⟨329, 330, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_254 :
    m9t10_07_evBoxOk 4 ⟨330, 331, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_255 :
    m9t10_07_evBoxOk 4 ⟨331, 332, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_256 :
    m9t10_07_evBoxOk 4 ⟨332, 333, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_257 :
    m9t10_07_evBoxOk 4 ⟨333, 334, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_258 :
    m9t10_07_evBoxOk 4 ⟨334, 335, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_259 :
    m9t10_07_evBoxOk 4 ⟨335, 336, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_260 :
    m9t10_07_evBoxOk 4 ⟨336, 337, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_261 :
    m9t10_07_evBoxOk 4 ⟨337, 338, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_262 :
    m9t10_07_evBoxOk 4 ⟨338, 339, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_263 :
    m9t10_07_evBoxOk 4 ⟨339, 340, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_264 :
    m9t10_07_evBoxOk 4 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_265 :
    m9t10_07_evBoxOk 4 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_266 :
    m9t10_07_evBoxOk 4 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_267 :
    m9t10_07_evBoxOk 4 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_268 :
    m9t10_07_evBoxOk 4 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_269 :
    m9t10_07_evBoxOk 4 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_270 :
    m9t10_07_evBoxOk 4 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_271 :
    m9t10_07_evBoxOk 4 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_272 :
    m9t10_07_evBoxOk 4 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_273 :
    m9t10_07_evBoxOk 4 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_274 :
    m9t10_07_evBoxOk 4 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_275 :
    m9t10_07_evBoxOk 4 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_276 :
    m9t10_07_evBoxOk 4 ⟨352, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_277 :
    m9t10_07_evBoxOk 4 ⟨353, 354, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_278 :
    m9t10_07_evBoxOk 4 ⟨354, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_279 :
    m9t10_07_evBoxOk 4 ⟨355, 356, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_280 :
    m9t10_07_evBoxOk 4 ⟨356, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_281 :
    m9t10_07_evBoxOk 4 ⟨357, 358, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_282 :
    m9t10_07_evBoxOk 4 ⟨358, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_283 :
    m9t10_07_evBoxOk 4 ⟨359, 360, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_284 :
    m9t10_07_evBoxOk 4 ⟨360, 361, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_285 :
    m9t10_07_evBoxOk 4 ⟨361, 363, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_286 :
    m9t10_07_evBoxOk 4 ⟨363, 365, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_287 :
    m9t10_07_evBoxOk 4 ⟨365, 367, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_288 :
    m9t10_07_evBoxOk 4 ⟨367, 369, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_289 :
    m9t10_07_evBoxOk 4 ⟨369, 371, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_290 :
    m9t10_07_evBoxOk 4 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_291 :
    m9t10_07_evBoxOk 4 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_292 :
    m9t10_07_evBoxOk 4 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_293 :
    m9t10_07_evBoxOk 4 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_294 :
    m9t10_07_evBoxOk 4 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_295 :
    m9t10_07_evBoxOk 4 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_296 :
    m9t10_07_evBoxOk 4 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_297 :
    m9t10_07_evBoxOk 4 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_298 :
    m9t10_07_evBoxOk 4 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_299 :
    m9t10_07_evBoxOk 4 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_300 :
    m9t10_07_evBoxOk 4 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_301 :
    m9t10_07_evBoxOk 4 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_302 :
    m9t10_07_evBoxOk 4 ⟨395, 399, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_303 :
    m9t10_07_evBoxOk 4 ⟨399, 403, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_304 :
    m9t10_07_evBoxOk 4 ⟨403, 407, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_305 :
    m9t10_07_evBoxOk 4 ⟨407, 411, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_306 :
    m9t10_07_evBoxOk 4 ⟨411, 415, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_307 :
    m9t10_07_evBoxOk 4 ⟨415, 419, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_308 :
    m9t10_07_evBoxOk 4 ⟨419, 423, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_309 :
    m9t10_07_evBoxOk 4 ⟨423, 427, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_310 :
    m9t10_07_evBoxOk 4 ⟨427, 431, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_311 :
    m9t10_07_evBoxOk 4 ⟨431, 435, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_312 :
    m9t10_07_evBoxOk 4 ⟨435, 439, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_313 :
    m9t10_07_evBoxOk 4 ⟨439, 443, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_314 :
    m9t10_07_evBoxOk 4 ⟨443, 447, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_315 :
    m9t10_07_evBoxOk 4 ⟨447, 451, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_316 :
    m9t10_07_evBoxOk 4 ⟨451, 455, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_317 :
    m9t10_07_evBoxOk 4 ⟨455, 459, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_318 :
    m9t10_07_evBoxOk 4 ⟨459, 467, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_319 :
    m9t10_07_evBoxOk 4 ⟨467, 475, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_320 :
    m9t10_07_evBoxOk 4 ⟨475, 483, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_321 :
    m9t10_07_evBoxOk 4 ⟨483, 491, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_322 :
    m9t10_07_evBoxOk 4 ⟨491, 499, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_323 :
    m9t10_07_evBoxOk 4 ⟨499, 507, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_324 :
    m9t10_07_evBoxOk 4 ⟨507, 515, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_325 :
    m9t10_07_evBoxOk 4 ⟨515, 523, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_326 :
    m9t10_07_evBoxOk 4 ⟨523, 531, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_327 :
    m9t10_07_evBoxOk 4 ⟨531, 539, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_328 :
    m9t10_07_evBoxOk 4 ⟨539, 547, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_329 :
    m9t10_07_evBoxOk 4 ⟨547, 555, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_330 :
    m9t10_07_evBoxOk 4 ⟨555, 563, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_331 :
    m9t10_07_evBoxOk 4 ⟨563, 571, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_332 :
    m9t10_07_evBoxOk 4 ⟨571, 579, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_333 :
    m9t10_07_evBoxOk 4 ⟨579, 587, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_334 :
    m9t10_07_evBoxOk 4 ⟨587, 595, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_335 :
    m9t10_07_evBoxOk 4 ⟨595, 611, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_336 :
    m9t10_07_evBoxOk 4 ⟨611, 627, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_337 :
    m9t10_07_evBoxOk 4 ⟨627, 643, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_338 :
    m9t10_07_evBoxOk 4 ⟨643, 659, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_339 :
    m9t10_07_evBoxOk 4 ⟨659, 675, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_340 :
    m9t10_07_evBoxOk 4 ⟨675, 691, 32, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_341 :
    m9t10_07_evBoxOk 4 ⟨691, 707, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_342 :
    m9t10_07_evBoxOk 4 ⟨707, 723, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_343 :
    m9t10_07_evBoxOk 4 ⟨723, 739, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_344 :
    m9t10_07_evBoxOk 4 ⟨739, 755, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_345 :
    m9t10_07_evBoxOk 4 ⟨755, 771, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_346 :
    m9t10_07_evBoxOk 4 ⟨771, 787, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_347 :
    m9t10_07_evBoxOk 4 ⟨787, 803, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_348 :
    m9t10_07_evBoxOk 4 ⟨803, 819, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_349 :
    m9t10_07_evBoxOk 4 ⟨819, 835, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_350 :
    m9t10_07_evBoxOk 4 ⟨835, 851, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_351 :
    m9t10_07_evBoxOk 4 ⟨851, 867, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_352 :
    m9t10_07_evBoxOk 4 ⟨867, 883, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_353 :
    m9t10_07_evBoxOk 4 ⟨883, 915, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_354 :
    m9t10_07_evBoxOk 4 ⟨915, 947, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_355 :
    m9t10_07_evBoxOk 4 ⟨947, 979, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_356 :
    m9t10_07_evBoxOk 4 ⟨979, 1011, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_357 :
    m9t10_07_evBoxOk 4 ⟨1011, 1043, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_358 :
    m9t10_07_evBoxOk 4 ⟨1043, 1075, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_359 :
    m9t10_07_evBoxOk 4 ⟨1075, 1107, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_360 :
    m9t10_07_evBoxOk 4 ⟨1107, 1139, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_361 :
    m9t10_07_evBoxOk 4 ⟨1139, 1171, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_362 :
    m9t10_07_evBoxOk 4 ⟨1171, 1203, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_363 :
    m9t10_07_evBoxOk 4 ⟨1203, 1235, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_364 :
    m9t10_07_evBoxOk 4 ⟨1235, 1267, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_365 :
    m9t10_07_evBoxOk 4 ⟨1267, 1299, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_366 :
    m9t10_07_evBoxOk 4 ⟨1299, 1331, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_367 :
    m9t10_07_evBoxOk 4 ⟨1331, 1363, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_368 :
    m9t10_07_evBoxOk 4 ⟨1363, 1395, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_369 :
    m9t10_07_evBoxOk 4 ⟨1395, 1427, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_370 :
    m9t10_07_evBoxOk 4 ⟨1427, 1459, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_371 :
    m9t10_07_evBoxOk 4 ⟨1459, 1491, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_372 :
    m9t10_07_evBoxOk 4 ⟨1491, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      841 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      5 1 (m9t10_07_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_59 <|
  hr
private theorem m9t10_07_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      461 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      841 128 (m9t10_07_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_119 <|
  hr
private theorem m9t10_07_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      521 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      461 64 (m9t10_07_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_179 <|
  hr
private theorem m9t10_07_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      316 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      521 64 (m9t10_07_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_239 <|
  hr
private theorem m9t10_07_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      391 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      316 32 (m9t10_07_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_299 <|
  hr
private theorem m9t10_07_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      1107 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      391 32 (m9t10_07_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_359 <|
  hr
private theorem m9t10_07_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      1107 32 m9t10_07_ev4_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev4_372 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t10_07_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      4 48 1
      5 1 m9t10_07_ev4_boxes = true :=
  m9t10_07_ev4_ok_s0 <|
  m9t10_07_ev4_ok_s1 <|
  m9t10_07_ev4_ok_s2 <|
  m9t10_07_ev4_ok_s3 <|
  m9t10_07_ev4_ok_s4 <|
  m9t10_07_ev4_ok_s5 <|
  m9t10_07_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
