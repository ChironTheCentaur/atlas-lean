/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00aCore

/-!
# Mixed Even Chunk 2 for `[0.516,0.5165]x[1.3725,1.3735]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9sbb_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00a_ev4_0 :
    m9sbb_00a_evBoxOk 4 ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_1 :
    m9sbb_00a_evBoxOk 4 ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_2 :
    m9sbb_00a_evBoxOk 4 ⟨643, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_3 :
    m9sbb_00a_evBoxOk 4 ⟨647, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_4 :
    m9sbb_00a_evBoxOk 4 ⟨651, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_5 :
    m9sbb_00a_evBoxOk 4 ⟨655, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_6 :
    m9sbb_00a_evBoxOk 4 ⟨659, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_7 :
    m9sbb_00a_evBoxOk 4 ⟨663, 665, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_8 :
    m9sbb_00a_evBoxOk 4 ⟨665, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_9 :
    m9sbb_00a_evBoxOk 4 ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_10 :
    m9sbb_00a_evBoxOk 4 ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_11 :
    m9sbb_00a_evBoxOk 4 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_12 :
    m9sbb_00a_evBoxOk 4 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_13 :
    m9sbb_00a_evBoxOk 4 ⟨675, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_14 :
    m9sbb_00a_evBoxOk 4 ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_15 :
    m9sbb_00a_evBoxOk 4 ⟨679, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_16 :
    m9sbb_00a_evBoxOk 4 ⟨681, 683, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_17 :
    m9sbb_00a_evBoxOk 4 ⟨683, 684, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_18 :
    m9sbb_00a_evBoxOk 4 ⟨684, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_19 :
    m9sbb_00a_evBoxOk 4 ⟨685, 686, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_20 :
    m9sbb_00a_evBoxOk 4 ⟨686, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_21 :
    m9sbb_00a_evBoxOk 4 ⟨687, 688, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_22 :
    m9sbb_00a_evBoxOk 4 ⟨688, 689, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_23 :
    m9sbb_00a_evBoxOk 4 ⟨689, 690, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_24 :
    m9sbb_00a_evBoxOk 4 ⟨690, 691, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_25 :
    m9sbb_00a_evBoxOk 4 ⟨691, 692, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_26 :
    m9sbb_00a_evBoxOk 4 ⟨692, 693, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_27 :
    m9sbb_00a_evBoxOk 4 ⟨693, 694, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_28 :
    m9sbb_00a_evBoxOk 4 ⟨694, 695, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_29 :
    m9sbb_00a_evBoxOk 4 ⟨695, 696, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_30 :
    m9sbb_00a_evBoxOk 4 ⟨696, 697, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_31 :
    m9sbb_00a_evBoxOk 4 ⟨697, 698, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_32 :
    m9sbb_00a_evBoxOk 4 ⟨698, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_33 :
    m9sbb_00a_evBoxOk 4 ⟨699, 700, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_34 :
    m9sbb_00a_evBoxOk 4 ⟨700, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_35 :
    m9sbb_00a_evBoxOk 4 ⟨701, 702, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_36 :
    m9sbb_00a_evBoxOk 4 ⟨702, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_37 :
    m9sbb_00a_evBoxOk 4 ⟨703, 705, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_38 :
    m9sbb_00a_evBoxOk 4 ⟨705, 707, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_39 :
    m9sbb_00a_evBoxOk 4 ⟨707, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_40 :
    m9sbb_00a_evBoxOk 4 ⟨709, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_41 :
    m9sbb_00a_evBoxOk 4 ⟨711, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_42 :
    m9sbb_00a_evBoxOk 4 ⟨713, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_43 :
    m9sbb_00a_evBoxOk 4 ⟨715, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_44 :
    m9sbb_00a_evBoxOk 4 ⟨717, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_45 :
    m9sbb_00a_evBoxOk 4 ⟨719, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_46 :
    m9sbb_00a_evBoxOk 4 ⟨721, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_47 :
    m9sbb_00a_evBoxOk 4 ⟨723, 725, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_48 :
    m9sbb_00a_evBoxOk 4 ⟨725, 727, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_49 :
    m9sbb_00a_evBoxOk 4 ⟨727, 729, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_50 :
    m9sbb_00a_evBoxOk 4 ⟨729, 731, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_51 :
    m9sbb_00a_evBoxOk 4 ⟨731, 733, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_52 :
    m9sbb_00a_evBoxOk 4 ⟨733, 737, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_53 :
    m9sbb_00a_evBoxOk 4 ⟨737, 741, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_54 :
    m9sbb_00a_evBoxOk 4 ⟨741, 745, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_55 :
    m9sbb_00a_evBoxOk 4 ⟨745, 749, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_56 :
    m9sbb_00a_evBoxOk 4 ⟨749, 753, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_57 :
    m9sbb_00a_evBoxOk 4 ⟨753, 757, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_58 :
    m9sbb_00a_evBoxOk 4 ⟨757, 761, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_59 :
    m9sbb_00a_evBoxOk 4 ⟨761, 765, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_60 :
    m9sbb_00a_evBoxOk 4 ⟨765, 769, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_61 :
    m9sbb_00a_evBoxOk 4 ⟨769, 773, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_62 :
    m9sbb_00a_evBoxOk 4 ⟨773, 777, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_63 :
    m9sbb_00a_evBoxOk 4 ⟨777, 781, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_64 :
    m9sbb_00a_evBoxOk 4 ⟨781, 785, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_65 :
    m9sbb_00a_evBoxOk 4 ⟨785, 789, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_66 :
    m9sbb_00a_evBoxOk 4 ⟨789, 793, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_67 :
    m9sbb_00a_evBoxOk 4 ⟨793, 797, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_68 :
    m9sbb_00a_evBoxOk 4 ⟨797, 801, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_69 :
    m9sbb_00a_evBoxOk 4 ⟨801, 805, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_70 :
    m9sbb_00a_evBoxOk 4 ⟨805, 809, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_71 :
    m9sbb_00a_evBoxOk 4 ⟨809, 813, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_72 :
    m9sbb_00a_evBoxOk 4 ⟨813, 817, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_73 :
    m9sbb_00a_evBoxOk 4 ⟨817, 821, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_74 :
    m9sbb_00a_evBoxOk 4 ⟨821, 825, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_75 :
    m9sbb_00a_evBoxOk 4 ⟨825, 829, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_76 :
    m9sbb_00a_evBoxOk 4 ⟨829, 833, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_77 :
    m9sbb_00a_evBoxOk 4 ⟨833, 837, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_78 :
    m9sbb_00a_evBoxOk 4 ⟨837, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_79 :
    m9sbb_00a_evBoxOk 4 ⟨841, 845, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_80 :
    m9sbb_00a_evBoxOk 4 ⟨845, 849, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_81 :
    m9sbb_00a_evBoxOk 4 ⟨849, 851, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_82 :
    m9sbb_00a_evBoxOk 4 ⟨851, 853, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_83 :
    m9sbb_00a_evBoxOk 4 ⟨853, 855, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_84 :
    m9sbb_00a_evBoxOk 4 ⟨855, 857, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_85 :
    m9sbb_00a_evBoxOk 4 ⟨857, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_86 :
    m9sbb_00a_evBoxOk 4 ⟨859, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_87 :
    m9sbb_00a_evBoxOk 4 ⟨861, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_88 :
    m9sbb_00a_evBoxOk 4 ⟨863, 865, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_89 :
    m9sbb_00a_evBoxOk 4 ⟨865, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_90 :
    m9sbb_00a_evBoxOk 4 ⟨867, 869, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_91 :
    m9sbb_00a_evBoxOk 4 ⟨869, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_92 :
    m9sbb_00a_evBoxOk 4 ⟨871, 873, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_93 :
    m9sbb_00a_evBoxOk 4 ⟨873, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_94 :
    m9sbb_00a_evBoxOk 4 ⟨875, 877, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_95 :
    m9sbb_00a_evBoxOk 4 ⟨877, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_96 :
    m9sbb_00a_evBoxOk 4 ⟨879, 881, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_97 :
    m9sbb_00a_evBoxOk 4 ⟨881, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_98 :
    m9sbb_00a_evBoxOk 4 ⟨883, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_99 :
    m9sbb_00a_evBoxOk 4 ⟨885, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_100 :
    m9sbb_00a_evBoxOk 4 ⟨887, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_101 :
    m9sbb_00a_evBoxOk 4 ⟨889, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_102 :
    m9sbb_00a_evBoxOk 4 ⟨891, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_103 :
    m9sbb_00a_evBoxOk 4 ⟨893, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_104 :
    m9sbb_00a_evBoxOk 4 ⟨895, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_105 :
    m9sbb_00a_evBoxOk 4 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_106 :
    m9sbb_00a_evBoxOk 4 ⟨899, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_107 :
    m9sbb_00a_evBoxOk 4 ⟨901, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_108 :
    m9sbb_00a_evBoxOk 4 ⟨903, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_109 :
    m9sbb_00a_evBoxOk 4 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_110 :
    m9sbb_00a_evBoxOk 4 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_111 :
    m9sbb_00a_evBoxOk 4 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_112 :
    m9sbb_00a_evBoxOk 4 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_113 :
    m9sbb_00a_evBoxOk 4 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_114 :
    m9sbb_00a_evBoxOk 4 ⟨915, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_115 :
    m9sbb_00a_evBoxOk 4 ⟨917, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_116 :
    m9sbb_00a_evBoxOk 4 ⟨919, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_117 :
    m9sbb_00a_evBoxOk 4 ⟨921, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_118 :
    m9sbb_00a_evBoxOk 4 ⟨923, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_119 :
    m9sbb_00a_evBoxOk 4 ⟨925, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_120 :
    m9sbb_00a_evBoxOk 4 ⟨927, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_121 :
    m9sbb_00a_evBoxOk 4 ⟨929, 931, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_122 :
    m9sbb_00a_evBoxOk 4 ⟨931, 933, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_123 :
    m9sbb_00a_evBoxOk 4 ⟨933, 935, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_124 :
    m9sbb_00a_evBoxOk 4 ⟨935, 937, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_125 :
    m9sbb_00a_evBoxOk 4 ⟨937, 939, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_126 :
    m9sbb_00a_evBoxOk 4 ⟨939, 941, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_127 :
    m9sbb_00a_evBoxOk 4 ⟨941, 943, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_128 :
    m9sbb_00a_evBoxOk 4 ⟨943, 945, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_129 :
    m9sbb_00a_evBoxOk 4 ⟨945, 946, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_130 :
    m9sbb_00a_evBoxOk 4 ⟨946, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_131 :
    m9sbb_00a_evBoxOk 4 ⟨947, 948, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_132 :
    m9sbb_00a_evBoxOk 4 ⟨948, 949, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_133 :
    m9sbb_00a_evBoxOk 4 ⟨949, 950, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_134 :
    m9sbb_00a_evBoxOk 4 ⟨950, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_135 :
    m9sbb_00a_evBoxOk 4 ⟨951, 952, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_136 :
    m9sbb_00a_evBoxOk 4 ⟨952, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_137 :
    m9sbb_00a_evBoxOk 4 ⟨953, 954, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_138 :
    m9sbb_00a_evBoxOk 4 ⟨954, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_139 :
    m9sbb_00a_evBoxOk 4 ⟨955, 956, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_140 :
    m9sbb_00a_evBoxOk 4 ⟨956, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_141 :
    m9sbb_00a_evBoxOk 4 ⟨957, 958, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_142 :
    m9sbb_00a_evBoxOk 4 ⟨958, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_143 :
    m9sbb_00a_evBoxOk 4 ⟨959, 960, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_144 :
    m9sbb_00a_evBoxOk 4 ⟨960, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_145 :
    m9sbb_00a_evBoxOk 4 ⟨961, 962, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_146 :
    m9sbb_00a_evBoxOk 4 ⟨962, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_147 :
    m9sbb_00a_evBoxOk 4 ⟨963, 964, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_148 :
    m9sbb_00a_evBoxOk 4 ⟨964, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_149 :
    m9sbb_00a_evBoxOk 4 ⟨965, 966, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_150 :
    m9sbb_00a_evBoxOk 4 ⟨966, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_151 :
    m9sbb_00a_evBoxOk 4 ⟨967, 968, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_152 :
    m9sbb_00a_evBoxOk 4 ⟨968, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_153 :
    m9sbb_00a_evBoxOk 4 ⟨969, 970, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_154 :
    m9sbb_00a_evBoxOk 4 ⟨970, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_155 :
    m9sbb_00a_evBoxOk 4 ⟨971, 972, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_156 :
    m9sbb_00a_evBoxOk 4 ⟨972, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_157 :
    m9sbb_00a_evBoxOk 4 ⟨973, 974, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_158 :
    m9sbb_00a_evBoxOk 4 ⟨974, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_159 :
    m9sbb_00a_evBoxOk 4 ⟨975, 976, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_160 :
    m9sbb_00a_evBoxOk 4 ⟨976, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_161 :
    m9sbb_00a_evBoxOk 4 ⟨977, 978, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_162 :
    m9sbb_00a_evBoxOk 4 ⟨978, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_163 :
    m9sbb_00a_evBoxOk 4 ⟨979, 980, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_164 :
    m9sbb_00a_evBoxOk 4 ⟨980, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_165 :
    m9sbb_00a_evBoxOk 4 ⟨981, 982, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_166 :
    m9sbb_00a_evBoxOk 4 ⟨982, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_167 :
    m9sbb_00a_evBoxOk 4 ⟨983, 984, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_168 :
    m9sbb_00a_evBoxOk 4 ⟨984, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_169 :
    m9sbb_00a_evBoxOk 4 ⟨985, 986, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_170 :
    m9sbb_00a_evBoxOk 4 ⟨986, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_171 :
    m9sbb_00a_evBoxOk 4 ⟨987, 988, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_172 :
    m9sbb_00a_evBoxOk 4 ⟨988, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_173 :
    m9sbb_00a_evBoxOk 4 ⟨989, 990, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_174 :
    m9sbb_00a_evBoxOk 4 ⟨495, 496, 64, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_175 :
    m9sbb_00a_evBoxOk 4 ⟨496, 497, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_176 :
    m9sbb_00a_evBoxOk 4 ⟨497, 498, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_177 :
    m9sbb_00a_evBoxOk 4 ⟨498, 499, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_178 :
    m9sbb_00a_evBoxOk 4 ⟨499, 500, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_179 :
    m9sbb_00a_evBoxOk 4 ⟨500, 501, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_180 :
    m9sbb_00a_evBoxOk 4 ⟨501, 502, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_181 :
    m9sbb_00a_evBoxOk 4 ⟨502, 503, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_182 :
    m9sbb_00a_evBoxOk 4 ⟨503, 504, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_183 :
    m9sbb_00a_evBoxOk 4 ⟨504, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_184 :
    m9sbb_00a_evBoxOk 4 ⟨505, 506, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_185 :
    m9sbb_00a_evBoxOk 4 ⟨506, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_186 :
    m9sbb_00a_evBoxOk 4 ⟨507, 508, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_187 :
    m9sbb_00a_evBoxOk 4 ⟨508, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_188 :
    m9sbb_00a_evBoxOk 4 ⟨509, 510, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_189 :
    m9sbb_00a_evBoxOk 4 ⟨510, 511, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_190 :
    m9sbb_00a_evBoxOk 4 ⟨511, 512, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_191 :
    m9sbb_00a_evBoxOk 4 ⟨512, 513, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_192 :
    m9sbb_00a_evBoxOk 4 ⟨513, 514, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_193 :
    m9sbb_00a_evBoxOk 4 ⟨514, 515, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_194 :
    m9sbb_00a_evBoxOk 4 ⟨515, 516, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_195 :
    m9sbb_00a_evBoxOk 4 ⟨516, 517, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_196 :
    m9sbb_00a_evBoxOk 4 ⟨517, 518, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_197 :
    m9sbb_00a_evBoxOk 4 ⟨518, 519, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_198 :
    m9sbb_00a_evBoxOk 4 ⟨519, 520, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_199 :
    m9sbb_00a_evBoxOk 4 ⟨520, 521, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_200 :
    m9sbb_00a_evBoxOk 4 ⟨521, 522, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_201 :
    m9sbb_00a_evBoxOk 4 ⟨522, 523, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_202 :
    m9sbb_00a_evBoxOk 4 ⟨523, 524, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_203 :
    m9sbb_00a_evBoxOk 4 ⟨524, 525, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_204 :
    m9sbb_00a_evBoxOk 4 ⟨525, 526, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_205 :
    m9sbb_00a_evBoxOk 4 ⟨526, 527, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_206 :
    m9sbb_00a_evBoxOk 4 ⟨527, 528, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_207 :
    m9sbb_00a_evBoxOk 4 ⟨528, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_208 :
    m9sbb_00a_evBoxOk 4 ⟨529, 530, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_209 :
    m9sbb_00a_evBoxOk 4 ⟨530, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_210 :
    m9sbb_00a_evBoxOk 4 ⟨531, 532, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_211 :
    m9sbb_00a_evBoxOk 4 ⟨532, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_212 :
    m9sbb_00a_evBoxOk 4 ⟨533, 534, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_213 :
    m9sbb_00a_evBoxOk 4 ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_214 :
    m9sbb_00a_evBoxOk 4 ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_215 :
    m9sbb_00a_evBoxOk 4 ⟨536, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_216 :
    m9sbb_00a_evBoxOk 4 ⟨537, 538, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_217 :
    m9sbb_00a_evBoxOk 4 ⟨538, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_218 :
    m9sbb_00a_evBoxOk 4 ⟨539, 540, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_219 :
    m9sbb_00a_evBoxOk 4 ⟨540, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_220 :
    m9sbb_00a_evBoxOk 4 ⟨541, 542, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_221 :
    m9sbb_00a_evBoxOk 4 ⟨542, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_222 :
    m9sbb_00a_evBoxOk 4 ⟨543, 544, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_223 :
    m9sbb_00a_evBoxOk 4 ⟨544, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_224 :
    m9sbb_00a_evBoxOk 4 ⟨545, 546, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_225 :
    m9sbb_00a_evBoxOk 4 ⟨546, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_226 :
    m9sbb_00a_evBoxOk 4 ⟨547, 548, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_227 :
    m9sbb_00a_evBoxOk 4 ⟨548, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_228 :
    m9sbb_00a_evBoxOk 4 ⟨549, 550, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_229 :
    m9sbb_00a_evBoxOk 4 ⟨550, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_230 :
    m9sbb_00a_evBoxOk 4 ⟨551, 552, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_231 :
    m9sbb_00a_evBoxOk 4 ⟨552, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_232 :
    m9sbb_00a_evBoxOk 4 ⟨553, 554, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_233 :
    m9sbb_00a_evBoxOk 4 ⟨554, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_234 :
    m9sbb_00a_evBoxOk 4 ⟨555, 556, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_235 :
    m9sbb_00a_evBoxOk 4 ⟨556, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_236 :
    m9sbb_00a_evBoxOk 4 ⟨557, 558, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_237 :
    m9sbb_00a_evBoxOk 4 ⟨558, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_238 :
    m9sbb_00a_evBoxOk 4 ⟨559, 560, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_239 :
    m9sbb_00a_evBoxOk 4 ⟨560, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_240 :
    m9sbb_00a_evBoxOk 4 ⟨561, 562, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_241 :
    m9sbb_00a_evBoxOk 4 ⟨562, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_242 :
    m9sbb_00a_evBoxOk 4 ⟨563, 564, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_243 :
    m9sbb_00a_evBoxOk 4 ⟨564, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_244 :
    m9sbb_00a_evBoxOk 4 ⟨565, 566, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_245 :
    m9sbb_00a_evBoxOk 4 ⟨566, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_246 :
    m9sbb_00a_evBoxOk 4 ⟨567, 568, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_247 :
    m9sbb_00a_evBoxOk 4 ⟨284, 285, 32, 20, 9, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_248 :
    m9sbb_00a_evBoxOk 4 ⟨285, 286, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_249 :
    m9sbb_00a_evBoxOk 4 ⟨286, 287, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_250 :
    m9sbb_00a_evBoxOk 4 ⟨287, 288, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_251 :
    m9sbb_00a_evBoxOk 4 ⟨288, 289, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_252 :
    m9sbb_00a_evBoxOk 4 ⟨289, 290, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_253 :
    m9sbb_00a_evBoxOk 4 ⟨290, 291, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_254 :
    m9sbb_00a_evBoxOk 4 ⟨291, 292, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_255 :
    m9sbb_00a_evBoxOk 4 ⟨292, 293, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_256 :
    m9sbb_00a_evBoxOk 4 ⟨293, 294, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_257 :
    m9sbb_00a_evBoxOk 4 ⟨588, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_258 :
    m9sbb_00a_evBoxOk 4 ⟨589, 590, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_259 :
    m9sbb_00a_evBoxOk 4 ⟨590, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_260 :
    m9sbb_00a_evBoxOk 4 ⟨591, 592, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_261 :
    m9sbb_00a_evBoxOk 4 ⟨592, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_262 :
    m9sbb_00a_evBoxOk 4 ⟨593, 594, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_263 :
    m9sbb_00a_evBoxOk 4 ⟨594, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_264 :
    m9sbb_00a_evBoxOk 4 ⟨595, 596, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_265 :
    m9sbb_00a_evBoxOk 4 ⟨596, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_266 :
    m9sbb_00a_evBoxOk 4 ⟨597, 598, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_267 :
    m9sbb_00a_evBoxOk 4 ⟨598, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_268 :
    m9sbb_00a_evBoxOk 4 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_269 :
    m9sbb_00a_evBoxOk 4 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_270 :
    m9sbb_00a_evBoxOk 4 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_271 :
    m9sbb_00a_evBoxOk 4 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_272 :
    m9sbb_00a_evBoxOk 4 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_273 :
    m9sbb_00a_evBoxOk 4 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_274 :
    m9sbb_00a_evBoxOk 4 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_275 :
    m9sbb_00a_evBoxOk 4 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_276 :
    m9sbb_00a_evBoxOk 4 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_277 :
    m9sbb_00a_evBoxOk 4 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_278 :
    m9sbb_00a_evBoxOk 4 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_279 :
    m9sbb_00a_evBoxOk 4 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_280 :
    m9sbb_00a_evBoxOk 4 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_281 :
    m9sbb_00a_evBoxOk 4 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_282 :
    m9sbb_00a_evBoxOk 4 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_283 :
    m9sbb_00a_evBoxOk 4 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_284 :
    m9sbb_00a_evBoxOk 4 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_285 :
    m9sbb_00a_evBoxOk 4 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_286 :
    m9sbb_00a_evBoxOk 4 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_287 :
    m9sbb_00a_evBoxOk 4 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_288 :
    m9sbb_00a_evBoxOk 4 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_289 :
    m9sbb_00a_evBoxOk 4 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_290 :
    m9sbb_00a_evBoxOk 4 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_291 :
    m9sbb_00a_evBoxOk 4 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_292 :
    m9sbb_00a_evBoxOk 4 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_293 :
    m9sbb_00a_evBoxOk 4 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_294 :
    m9sbb_00a_evBoxOk 4 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_295 :
    m9sbb_00a_evBoxOk 4 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_296 :
    m9sbb_00a_evBoxOk 4 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_297 :
    m9sbb_00a_evBoxOk 4 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_298 :
    m9sbb_00a_evBoxOk 4 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_299 :
    m9sbb_00a_evBoxOk 4 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_300 :
    m9sbb_00a_evBoxOk 4 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_301 :
    m9sbb_00a_evBoxOk 4 ⟨632, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_302 :
    m9sbb_00a_evBoxOk 4 ⟨633, 634, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_303 :
    m9sbb_00a_evBoxOk 4 ⟨634, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_304 :
    m9sbb_00a_evBoxOk 4 ⟨635, 636, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_305 :
    m9sbb_00a_evBoxOk 4 ⟨636, 637, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_306 :
    m9sbb_00a_evBoxOk 4 ⟨637, 638, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_307 :
    m9sbb_00a_evBoxOk 4 ⟨638, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_308 :
    m9sbb_00a_evBoxOk 4 ⟨639, 640, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_309 :
    m9sbb_00a_evBoxOk 4 ⟨640, 641, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_310 :
    m9sbb_00a_evBoxOk 4 ⟨641, 642, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_311 :
    m9sbb_00a_evBoxOk 4 ⟨642, 643, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_312 :
    m9sbb_00a_evBoxOk 4 ⟨643, 644, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_313 :
    m9sbb_00a_evBoxOk 4 ⟨644, 645, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_314 :
    m9sbb_00a_evBoxOk 4 ⟨645, 646, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_315 :
    m9sbb_00a_evBoxOk 4 ⟨646, 647, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_316 :
    m9sbb_00a_evBoxOk 4 ⟨647, 648, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_317 :
    m9sbb_00a_evBoxOk 4 ⟨648, 649, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_318 :
    m9sbb_00a_evBoxOk 4 ⟨649, 650, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_319 :
    m9sbb_00a_evBoxOk 4 ⟨650, 651, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_320 :
    m9sbb_00a_evBoxOk 4 ⟨651, 652, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_321 :
    m9sbb_00a_evBoxOk 4 ⟨652, 653, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_322 :
    m9sbb_00a_evBoxOk 4 ⟨653, 654, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_323 :
    m9sbb_00a_evBoxOk 4 ⟨654, 655, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_324 :
    m9sbb_00a_evBoxOk 4 ⟨655, 656, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_325 :
    m9sbb_00a_evBoxOk 4 ⟨656, 657, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_326 :
    m9sbb_00a_evBoxOk 4 ⟨657, 658, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_327 :
    m9sbb_00a_evBoxOk 4 ⟨658, 659, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_328 :
    m9sbb_00a_evBoxOk 4 ⟨659, 660, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_329 :
    m9sbb_00a_evBoxOk 4 ⟨660, 661, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_330 :
    m9sbb_00a_evBoxOk 4 ⟨661, 662, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_331 :
    m9sbb_00a_evBoxOk 4 ⟨662, 663, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_332 :
    m9sbb_00a_evBoxOk 4 ⟨663, 664, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_333 :
    m9sbb_00a_evBoxOk 4 ⟨664, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_334 :
    m9sbb_00a_evBoxOk 4 ⟨665, 666, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_335 :
    m9sbb_00a_evBoxOk 4 ⟨666, 667, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_336 :
    m9sbb_00a_evBoxOk 4 ⟨667, 668, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_337 :
    m9sbb_00a_evBoxOk 4 ⟨668, 669, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_338 :
    m9sbb_00a_evBoxOk 4 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_339 :
    m9sbb_00a_evBoxOk 4 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_340 :
    m9sbb_00a_evBoxOk 4 ⟨671, 672, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_341 :
    m9sbb_00a_evBoxOk 4 ⟨672, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_342 :
    m9sbb_00a_evBoxOk 4 ⟨673, 674, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_343 :
    m9sbb_00a_evBoxOk 4 ⟨674, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_344 :
    m9sbb_00a_evBoxOk 4 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_345 :
    m9sbb_00a_evBoxOk 4 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_346 :
    m9sbb_00a_evBoxOk 4 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_347 :
    m9sbb_00a_evBoxOk 4 ⟨678, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_348 :
    m9sbb_00a_evBoxOk 4 ⟨679, 680, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_349 :
    m9sbb_00a_evBoxOk 4 ⟨680, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_350 :
    m9sbb_00a_evBoxOk 4 ⟨681, 682, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_351 :
    m9sbb_00a_evBoxOk 4 ⟨682, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_352 :
    m9sbb_00a_evBoxOk 4 ⟨683, 685, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_353 :
    m9sbb_00a_evBoxOk 4 ⟨685, 687, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_354 :
    m9sbb_00a_evBoxOk 4 ⟨687, 689, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_355 :
    m9sbb_00a_evBoxOk 4 ⟨689, 691, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_356 :
    m9sbb_00a_evBoxOk 4 ⟨691, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_357 :
    m9sbb_00a_evBoxOk 4 ⟨693, 695, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_358 :
    m9sbb_00a_evBoxOk 4 ⟨695, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_359 :
    m9sbb_00a_evBoxOk 4 ⟨697, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_360 :
    m9sbb_00a_evBoxOk 4 ⟨699, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_361 :
    m9sbb_00a_evBoxOk 4 ⟨701, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_362 :
    m9sbb_00a_evBoxOk 4 ⟨703, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_363 :
    m9sbb_00a_evBoxOk 4 ⟨705, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_364 :
    m9sbb_00a_evBoxOk 4 ⟨707, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_365 :
    m9sbb_00a_evBoxOk 4 ⟨709, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_366 :
    m9sbb_00a_evBoxOk 4 ⟨711, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_367 :
    m9sbb_00a_evBoxOk 4 ⟨713, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_368 :
    m9sbb_00a_evBoxOk 4 ⟨715, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_369 :
    m9sbb_00a_evBoxOk 4 ⟨717, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_370 :
    m9sbb_00a_evBoxOk 4 ⟨719, 721, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_371 :
    m9sbb_00a_evBoxOk 4 ⟨721, 723, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_372 :
    m9sbb_00a_evBoxOk 4 ⟨723, 725, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_373 :
    m9sbb_00a_evBoxOk 4 ⟨725, 727, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_374 :
    m9sbb_00a_evBoxOk 4 ⟨727, 731, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_375 :
    m9sbb_00a_evBoxOk 4 ⟨731, 735, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_376 :
    m9sbb_00a_evBoxOk 4 ⟨735, 739, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_377 :
    m9sbb_00a_evBoxOk 4 ⟨739, 743, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_378 :
    m9sbb_00a_evBoxOk 4 ⟨743, 747, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_379 :
    m9sbb_00a_evBoxOk 4 ⟨747, 751, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_380 :
    m9sbb_00a_evBoxOk 4 ⟨751, 755, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_381 :
    m9sbb_00a_evBoxOk 4 ⟨755, 759, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_382 :
    m9sbb_00a_evBoxOk 4 ⟨759, 763, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_383 :
    m9sbb_00a_evBoxOk 4 ⟨763, 767, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_384 :
    m9sbb_00a_evBoxOk 4 ⟨767, 771, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_385 :
    m9sbb_00a_evBoxOk 4 ⟨771, 775, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_386 :
    m9sbb_00a_evBoxOk 4 ⟨775, 779, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_387 :
    m9sbb_00a_evBoxOk 4 ⟨779, 783, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_388 :
    m9sbb_00a_evBoxOk 4 ⟨783, 787, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_389 :
    m9sbb_00a_evBoxOk 4 ⟨787, 791, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_390 :
    m9sbb_00a_evBoxOk 4 ⟨791, 795, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_391 :
    m9sbb_00a_evBoxOk 4 ⟨795, 799, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_392 :
    m9sbb_00a_evBoxOk 4 ⟨799, 803, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_393 :
    m9sbb_00a_evBoxOk 4 ⟨803, 807, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_394 :
    m9sbb_00a_evBoxOk 4 ⟨807, 811, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_395 :
    m9sbb_00a_evBoxOk 4 ⟨811, 815, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_396 :
    m9sbb_00a_evBoxOk 4 ⟨815, 823, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_397 :
    m9sbb_00a_evBoxOk 4 ⟨823, 831, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_398 :
    m9sbb_00a_evBoxOk 4 ⟨831, 839, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_399 :
    m9sbb_00a_evBoxOk 4 ⟨839, 847, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_400 :
    m9sbb_00a_evBoxOk 4 ⟨847, 855, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_401 :
    m9sbb_00a_evBoxOk 4 ⟨855, 863, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_402 :
    m9sbb_00a_evBoxOk 4 ⟨863, 871, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_403 :
    m9sbb_00a_evBoxOk 4 ⟨871, 879, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_404 :
    m9sbb_00a_evBoxOk 4 ⟨879, 887, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_405 :
    m9sbb_00a_evBoxOk 4 ⟨887, 895, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_406 :
    m9sbb_00a_evBoxOk 4 ⟨895, 903, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_407 :
    m9sbb_00a_evBoxOk 4 ⟨903, 911, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_408 :
    m9sbb_00a_evBoxOk 4 ⟨911, 919, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_409 :
    m9sbb_00a_evBoxOk 4 ⟨919, 927, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_410 :
    m9sbb_00a_evBoxOk 4 ⟨927, 935, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_411 :
    m9sbb_00a_evBoxOk 4 ⟨935, 943, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_412 :
    m9sbb_00a_evBoxOk 4 ⟨943, 951, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_413 :
    m9sbb_00a_evBoxOk 4 ⟨951, 959, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_414 :
    m9sbb_00a_evBoxOk 4 ⟨959, 967, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_415 :
    m9sbb_00a_evBoxOk 4 ⟨967, 975, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_416 :
    m9sbb_00a_evBoxOk 4 ⟨975, 983, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_417 :
    m9sbb_00a_evBoxOk 4 ⟨983, 991, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_418 :
    m9sbb_00a_evBoxOk 4 ⟨991, 1007, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_419 :
    m9sbb_00a_evBoxOk 4 ⟨1007, 1023, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_420 :
    m9sbb_00a_evBoxOk 4 ⟨1023, 1039, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_421 :
    m9sbb_00a_evBoxOk 4 ⟨1039, 1055, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_422 :
    m9sbb_00a_evBoxOk 4 ⟨1055, 1071, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_423 :
    m9sbb_00a_evBoxOk 4 ⟨1071, 1087, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_424 :
    m9sbb_00a_evBoxOk 4 ⟨1087, 1103, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_425 :
    m9sbb_00a_evBoxOk 4 ⟨1103, 1119, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_426 :
    m9sbb_00a_evBoxOk 4 ⟨1119, 1135, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_427 :
    m9sbb_00a_evBoxOk 4 ⟨1135, 1151, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_428 :
    m9sbb_00a_evBoxOk 4 ⟨1151, 1167, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_429 :
    m9sbb_00a_evBoxOk 4 ⟨1167, 1183, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_430 :
    m9sbb_00a_evBoxOk 4 ⟨1183, 1199, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_431 :
    m9sbb_00a_evBoxOk 4 ⟨1199, 1215, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_432 :
    m9sbb_00a_evBoxOk 4 ⟨1215, 1231, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_433 :
    m9sbb_00a_evBoxOk 4 ⟨1231, 1247, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_434 :
    m9sbb_00a_evBoxOk 4 ⟨1247, 1263, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_435 :
    m9sbb_00a_evBoxOk 4 ⟨1263, 1279, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_436 :
    m9sbb_00a_evBoxOk 4 ⟨1279, 1295, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_437 :
    m9sbb_00a_evBoxOk 4 ⟨1295, 1311, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_438 :
    m9sbb_00a_evBoxOk 4 ⟨1311, 1327, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_439 :
    m9sbb_00a_evBoxOk 4 ⟨1327, 1343, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_440 :
    m9sbb_00a_evBoxOk 4 ⟨1343, 1375, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_441 :
    m9sbb_00a_evBoxOk 4 ⟨1375, 1407, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_442 :
    m9sbb_00a_evBoxOk 4 ⟨1407, 1439, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_443 :
    m9sbb_00a_evBoxOk 4 ⟨1439, 1471, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_444 :
    m9sbb_00a_evBoxOk 4 ⟨1471, 1503, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_445 :
    m9sbb_00a_evBoxOk 4 ⟨1503, 1535, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_446 :
    m9sbb_00a_evBoxOk 4 ⟨1535, 1567, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_447 :
    m9sbb_00a_evBoxOk 4 ⟨1567, 1599, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_448 :
    m9sbb_00a_evBoxOk 4 ⟨1599, 1631, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_449 :
    m9sbb_00a_evBoxOk 4 ⟨1631, 1663, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_450 :
    m9sbb_00a_evBoxOk 4 ⟨1663, 1695, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_451 :
    m9sbb_00a_evBoxOk 4 ⟨1695, 1727, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_452 :
    m9sbb_00a_evBoxOk 4 ⟨1727, 1759, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_453 :
    m9sbb_00a_evBoxOk 4 ⟨1759, 1791, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_454 :
    m9sbb_00a_evBoxOk 4 ⟨1791, 1823, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_455 :
    m9sbb_00a_evBoxOk 4 ⟨1823, 1855, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_456 :
    m9sbb_00a_evBoxOk 4 ⟨1855, 1887, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_457 :
    m9sbb_00a_evBoxOk 4 ⟨1887, 1919, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_458 :
    m9sbb_00a_evBoxOk 4 ⟨1919, 1951, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_459 :
    m9sbb_00a_evBoxOk 4 ⟨1951, 1983, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_460 :
    m9sbb_00a_evBoxOk 4 ⟨1983, 2015, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_461 :
    m9sbb_00a_evBoxOk 4 ⟨2015, 2047, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_462 :
    m9sbb_00a_evBoxOk 4 ⟨2047, 2079, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_463 :
    m9sbb_00a_evBoxOk 4 ⟨2079, 2143, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_464 :
    m9sbb_00a_evBoxOk 4 ⟨2143, 2207, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_465 :
    m9sbb_00a_evBoxOk 4 ⟨2207, 2271, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_466 :
    m9sbb_00a_evBoxOk 4 ⟨2271, 2335, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_467 :
    m9sbb_00a_evBoxOk 4 ⟨2335, 2399, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_468 :
    m9sbb_00a_evBoxOk 4 ⟨2399, 2463, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_469 :
    m9sbb_00a_evBoxOk 4 ⟨2463, 2527, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_470 :
    m9sbb_00a_evBoxOk 4 ⟨2527, 2591, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_471 :
    m9sbb_00a_evBoxOk 4 ⟨2591, 2655, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_472 :
    m9sbb_00a_evBoxOk 4 ⟨2655, 2719, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_473 :
    m9sbb_00a_evBoxOk 4 ⟨2719, 2783, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_474 :
    m9sbb_00a_evBoxOk 4 ⟨2783, 2847, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_475 :
    m9sbb_00a_evBoxOk 4 ⟨2847, 2911, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_476 :
    m9sbb_00a_evBoxOk 4 ⟨2911, 2975, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_477 :
    m9sbb_00a_evBoxOk 4 ⟨2975, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      765 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      5 1 (m9sbb_00a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_59 <|
  hr
private theorem m9sbb_00a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      927 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      765 128 (m9sbb_00a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_119 <|
  hr
private theorem m9sbb_00a_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      501 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      927 128 (m9sbb_00a_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_179 <|
  hr
private theorem m9sbb_00a_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      561 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      501 64 (m9sbb_00a_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_239 <|
  hr
private theorem m9sbb_00a_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      631 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      561 64 (m9sbb_00a_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_299 <|
  hr
private theorem m9sbb_00a_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      699 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      631 64 (m9sbb_00a_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_359 <|
  hr
private theorem m9sbb_00a_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      1023 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      699 64 (m9sbb_00a_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_419 <|
  hr
private theorem m9sbb_00a_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      1023 64 m9sbb_00a_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_ev4_477 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9sbb_00a_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_m11 m9sbb_00a_m12 m9sbb_00a_m22
      m9sbb_00a_m11Col m9sbb_00a_m12Col m9sbb_00a_m22Col
      m9sbb_00a_hsI m9sbb_00a_hσI m9sbb_00a_heI
      4 48 1
      5 1 m9sbb_00a_ev4_boxes = true :=
  m9sbb_00a_ev4_ok_s0 <|
  m9sbb_00a_ev4_ok_s1 <|
  m9sbb_00a_ev4_ok_s2 <|
  m9sbb_00a_ev4_ok_s3 <|
  m9sbb_00a_ev4_ok_s4 <|
  m9sbb_00a_ev4_ok_s5 <|
  m9sbb_00a_ev4_ok_s6 <|
  m9sbb_00a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
