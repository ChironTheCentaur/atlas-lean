/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A31bbaCore

/-!
# Mixed Even Chunk 2 for `[0.516,0.5165]x[1.27875,1.28]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m8a_31bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_31bba_ev4_0 :
    m8a_31bba_evBoxOk 4 ⟨320, 321, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_1 :
    m8a_31bba_evBoxOk 4 ⟨321, 323, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_2 :
    m8a_31bba_evBoxOk 4 ⟨323, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_3 :
    m8a_31bba_evBoxOk 4 ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_4 :
    m8a_31bba_evBoxOk 4 ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_5 :
    m8a_31bba_evBoxOk 4 ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_6 :
    m8a_31bba_evBoxOk 4 ⟨331, 333, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_7 :
    m8a_31bba_evBoxOk 4 ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_8 :
    m8a_31bba_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_9 :
    m8a_31bba_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_10 :
    m8a_31bba_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_11 :
    m8a_31bba_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_12 :
    m8a_31bba_evBoxOk 4 ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_13 :
    m8a_31bba_evBoxOk 4 ⟨339, 340, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_14 :
    m8a_31bba_evBoxOk 4 ⟨340, 341, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_15 :
    m8a_31bba_evBoxOk 4 ⟨682, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_16 :
    m8a_31bba_evBoxOk 4 ⟨683, 684, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_17 :
    m8a_31bba_evBoxOk 4 ⟨684, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_18 :
    m8a_31bba_evBoxOk 4 ⟨685, 686, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_19 :
    m8a_31bba_evBoxOk 4 ⟨686, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_20 :
    m8a_31bba_evBoxOk 4 ⟨687, 688, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_21 :
    m8a_31bba_evBoxOk 4 ⟨688, 689, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_22 :
    m8a_31bba_evBoxOk 4 ⟨689, 690, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_23 :
    m8a_31bba_evBoxOk 4 ⟨690, 691, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_24 :
    m8a_31bba_evBoxOk 4 ⟨691, 692, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_25 :
    m8a_31bba_evBoxOk 4 ⟨692, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_26 :
    m8a_31bba_evBoxOk 4 ⟨693, 694, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_27 :
    m8a_31bba_evBoxOk 4 ⟨694, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_28 :
    m8a_31bba_evBoxOk 4 ⟨695, 697, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_29 :
    m8a_31bba_evBoxOk 4 ⟨697, 699, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_30 :
    m8a_31bba_evBoxOk 4 ⟨699, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_31 :
    m8a_31bba_evBoxOk 4 ⟨701, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_32 :
    m8a_31bba_evBoxOk 4 ⟨703, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_33 :
    m8a_31bba_evBoxOk 4 ⟨705, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_34 :
    m8a_31bba_evBoxOk 4 ⟨707, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_35 :
    m8a_31bba_evBoxOk 4 ⟨709, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_36 :
    m8a_31bba_evBoxOk 4 ⟨711, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_37 :
    m8a_31bba_evBoxOk 4 ⟨713, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_38 :
    m8a_31bba_evBoxOk 4 ⟨715, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_39 :
    m8a_31bba_evBoxOk 4 ⟨717, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_40 :
    m8a_31bba_evBoxOk 4 ⟨719, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_41 :
    m8a_31bba_evBoxOk 4 ⟨721, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_42 :
    m8a_31bba_evBoxOk 4 ⟨723, 725, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_43 :
    m8a_31bba_evBoxOk 4 ⟨725, 729, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_44 :
    m8a_31bba_evBoxOk 4 ⟨729, 733, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_45 :
    m8a_31bba_evBoxOk 4 ⟨733, 737, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_46 :
    m8a_31bba_evBoxOk 4 ⟨737, 741, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_47 :
    m8a_31bba_evBoxOk 4 ⟨741, 745, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_48 :
    m8a_31bba_evBoxOk 4 ⟨745, 749, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_49 :
    m8a_31bba_evBoxOk 4 ⟨749, 753, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_50 :
    m8a_31bba_evBoxOk 4 ⟨753, 757, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_51 :
    m8a_31bba_evBoxOk 4 ⟨757, 761, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_52 :
    m8a_31bba_evBoxOk 4 ⟨761, 765, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_53 :
    m8a_31bba_evBoxOk 4 ⟨765, 769, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_54 :
    m8a_31bba_evBoxOk 4 ⟨769, 773, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_55 :
    m8a_31bba_evBoxOk 4 ⟨773, 777, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_56 :
    m8a_31bba_evBoxOk 4 ⟨777, 781, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_57 :
    m8a_31bba_evBoxOk 4 ⟨781, 785, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_58 :
    m8a_31bba_evBoxOk 4 ⟨785, 789, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_59 :
    m8a_31bba_evBoxOk 4 ⟨789, 793, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_60 :
    m8a_31bba_evBoxOk 4 ⟨793, 797, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_61 :
    m8a_31bba_evBoxOk 4 ⟨797, 801, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_62 :
    m8a_31bba_evBoxOk 4 ⟨801, 805, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_63 :
    m8a_31bba_evBoxOk 4 ⟨805, 809, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_64 :
    m8a_31bba_evBoxOk 4 ⟨809, 813, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_65 :
    m8a_31bba_evBoxOk 4 ⟨813, 817, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_66 :
    m8a_31bba_evBoxOk 4 ⟨817, 821, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_67 :
    m8a_31bba_evBoxOk 4 ⟨821, 825, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_68 :
    m8a_31bba_evBoxOk 4 ⟨825, 827, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_69 :
    m8a_31bba_evBoxOk 4 ⟨827, 829, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_70 :
    m8a_31bba_evBoxOk 4 ⟨829, 831, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_71 :
    m8a_31bba_evBoxOk 4 ⟨831, 833, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_72 :
    m8a_31bba_evBoxOk 4 ⟨833, 835, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_73 :
    m8a_31bba_evBoxOk 4 ⟨835, 837, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_74 :
    m8a_31bba_evBoxOk 4 ⟨837, 839, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_75 :
    m8a_31bba_evBoxOk 4 ⟨839, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_76 :
    m8a_31bba_evBoxOk 4 ⟨841, 843, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_77 :
    m8a_31bba_evBoxOk 4 ⟨843, 845, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_78 :
    m8a_31bba_evBoxOk 4 ⟨845, 847, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_79 :
    m8a_31bba_evBoxOk 4 ⟨847, 849, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_80 :
    m8a_31bba_evBoxOk 4 ⟨849, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_81 :
    m8a_31bba_evBoxOk 4 ⟨851, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_82 :
    m8a_31bba_evBoxOk 4 ⟨853, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_83 :
    m8a_31bba_evBoxOk 4 ⟨855, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_84 :
    m8a_31bba_evBoxOk 4 ⟨857, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_85 :
    m8a_31bba_evBoxOk 4 ⟨859, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_86 :
    m8a_31bba_evBoxOk 4 ⟨861, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_87 :
    m8a_31bba_evBoxOk 4 ⟨863, 865, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_88 :
    m8a_31bba_evBoxOk 4 ⟨865, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_89 :
    m8a_31bba_evBoxOk 4 ⟨867, 869, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_90 :
    m8a_31bba_evBoxOk 4 ⟨869, 871, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_91 :
    m8a_31bba_evBoxOk 4 ⟨871, 873, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_92 :
    m8a_31bba_evBoxOk 4 ⟨873, 875, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_93 :
    m8a_31bba_evBoxOk 4 ⟨875, 877, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_94 :
    m8a_31bba_evBoxOk 4 ⟨877, 878, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_95 :
    m8a_31bba_evBoxOk 4 ⟨878, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_96 :
    m8a_31bba_evBoxOk 4 ⟨879, 880, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_97 :
    m8a_31bba_evBoxOk 4 ⟨880, 881, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_98 :
    m8a_31bba_evBoxOk 4 ⟨881, 882, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_99 :
    m8a_31bba_evBoxOk 4 ⟨882, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_100 :
    m8a_31bba_evBoxOk 4 ⟨883, 884, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_101 :
    m8a_31bba_evBoxOk 4 ⟨884, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_102 :
    m8a_31bba_evBoxOk 4 ⟨885, 886, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_103 :
    m8a_31bba_evBoxOk 4 ⟨886, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_104 :
    m8a_31bba_evBoxOk 4 ⟨887, 888, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_105 :
    m8a_31bba_evBoxOk 4 ⟨888, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_106 :
    m8a_31bba_evBoxOk 4 ⟨889, 890, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_107 :
    m8a_31bba_evBoxOk 4 ⟨890, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_108 :
    m8a_31bba_evBoxOk 4 ⟨891, 892, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_109 :
    m8a_31bba_evBoxOk 4 ⟨892, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_110 :
    m8a_31bba_evBoxOk 4 ⟨893, 894, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_111 :
    m8a_31bba_evBoxOk 4 ⟨894, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_112 :
    m8a_31bba_evBoxOk 4 ⟨895, 896, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_113 :
    m8a_31bba_evBoxOk 4 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_114 :
    m8a_31bba_evBoxOk 4 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_115 :
    m8a_31bba_evBoxOk 4 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_116 :
    m8a_31bba_evBoxOk 4 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_117 :
    m8a_31bba_evBoxOk 4 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_118 :
    m8a_31bba_evBoxOk 4 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_119 :
    m8a_31bba_evBoxOk 4 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_120 :
    m8a_31bba_evBoxOk 4 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_121 :
    m8a_31bba_evBoxOk 4 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_122 :
    m8a_31bba_evBoxOk 4 ⟨905, 907, 128, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_123 :
    m8a_31bba_evBoxOk 4 ⟨907, 909, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_124 :
    m8a_31bba_evBoxOk 4 ⟨909, 911, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_125 :
    m8a_31bba_evBoxOk 4 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_126 :
    m8a_31bba_evBoxOk 4 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_127 :
    m8a_31bba_evBoxOk 4 ⟨915, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_128 :
    m8a_31bba_evBoxOk 4 ⟨917, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_129 :
    m8a_31bba_evBoxOk 4 ⟨919, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_130 :
    m8a_31bba_evBoxOk 4 ⟨921, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_131 :
    m8a_31bba_evBoxOk 4 ⟨923, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_132 :
    m8a_31bba_evBoxOk 4 ⟨925, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_133 :
    m8a_31bba_evBoxOk 4 ⟨927, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_134 :
    m8a_31bba_evBoxOk 4 ⟨929, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_135 :
    m8a_31bba_evBoxOk 4 ⟨931, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_136 :
    m8a_31bba_evBoxOk 4 ⟨933, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_137 :
    m8a_31bba_evBoxOk 4 ⟨935, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_138 :
    m8a_31bba_evBoxOk 4 ⟨937, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_139 :
    m8a_31bba_evBoxOk 4 ⟨939, 941, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_140 :
    m8a_31bba_evBoxOk 4 ⟨941, 943, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_141 :
    m8a_31bba_evBoxOk 4 ⟨943, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_142 :
    m8a_31bba_evBoxOk 4 ⟨945, 947, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_143 :
    m8a_31bba_evBoxOk 4 ⟨947, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_144 :
    m8a_31bba_evBoxOk 4 ⟨949, 951, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_145 :
    m8a_31bba_evBoxOk 4 ⟨951, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_146 :
    m8a_31bba_evBoxOk 4 ⟨953, 955, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_147 :
    m8a_31bba_evBoxOk 4 ⟨955, 959, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_148 :
    m8a_31bba_evBoxOk 4 ⟨959, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_149 :
    m8a_31bba_evBoxOk 4 ⟨963, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_150 :
    m8a_31bba_evBoxOk 4 ⟨967, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_151 :
    m8a_31bba_evBoxOk 4 ⟨971, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_152 :
    m8a_31bba_evBoxOk 4 ⟨975, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_153 :
    m8a_31bba_evBoxOk 4 ⟨979, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_154 :
    m8a_31bba_evBoxOk 4 ⟨983, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_155 :
    m8a_31bba_evBoxOk 4 ⟨987, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_156 :
    m8a_31bba_evBoxOk 4 ⟨991, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_157 :
    m8a_31bba_evBoxOk 4 ⟨995, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_158 :
    m8a_31bba_evBoxOk 4 ⟨999, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_159 :
    m8a_31bba_evBoxOk 4 ⟨1003, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_160 :
    m8a_31bba_evBoxOk 4 ⟨1007, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_161 :
    m8a_31bba_evBoxOk 4 ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_162 :
    m8a_31bba_evBoxOk 4 ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_163 :
    m8a_31bba_evBoxOk 4 ⟨1019, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_164 :
    m8a_31bba_evBoxOk 4 ⟨1023, 1027, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_165 :
    m8a_31bba_evBoxOk 4 ⟨1027, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_166 :
    m8a_31bba_evBoxOk 4 ⟨1031, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_167 :
    m8a_31bba_evBoxOk 4 ⟨1035, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_168 :
    m8a_31bba_evBoxOk 4 ⟨1039, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_169 :
    m8a_31bba_evBoxOk 4 ⟨1043, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_170 :
    m8a_31bba_evBoxOk 4 ⟨1047, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_171 :
    m8a_31bba_evBoxOk 4 ⟨1051, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_172 :
    m8a_31bba_evBoxOk 4 ⟨1055, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_173 :
    m8a_31bba_evBoxOk 4 ⟨1059, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_174 :
    m8a_31bba_evBoxOk 4 ⟨1063, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_175 :
    m8a_31bba_evBoxOk 4 ⟨1067, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_176 :
    m8a_31bba_evBoxOk 4 ⟨1071, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_177 :
    m8a_31bba_evBoxOk 4 ⟨1075, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_178 :
    m8a_31bba_evBoxOk 4 ⟨1079, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_179 :
    m8a_31bba_evBoxOk 4 ⟨1083, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_180 :
    m8a_31bba_evBoxOk 4 ⟨1087, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_181 :
    m8a_31bba_evBoxOk 4 ⟨1091, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_182 :
    m8a_31bba_evBoxOk 4 ⟨1095, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_183 :
    m8a_31bba_evBoxOk 4 ⟨1099, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_184 :
    m8a_31bba_evBoxOk 4 ⟨1103, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_185 :
    m8a_31bba_evBoxOk 4 ⟨1107, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_186 :
    m8a_31bba_evBoxOk 4 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_187 :
    m8a_31bba_evBoxOk 4 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_188 :
    m8a_31bba_evBoxOk 4 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_189 :
    m8a_31bba_evBoxOk 4 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_190 :
    m8a_31bba_evBoxOk 4 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_191 :
    m8a_31bba_evBoxOk 4 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_192 :
    m8a_31bba_evBoxOk 4 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_193 :
    m8a_31bba_evBoxOk 4 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_194 :
    m8a_31bba_evBoxOk 4 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_195 :
    m8a_31bba_evBoxOk 4 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_196 :
    m8a_31bba_evBoxOk 4 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_197 :
    m8a_31bba_evBoxOk 4 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_198 :
    m8a_31bba_evBoxOk 4 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_199 :
    m8a_31bba_evBoxOk 4 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_200 :
    m8a_31bba_evBoxOk 4 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_201 :
    m8a_31bba_evBoxOk 4 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_202 :
    m8a_31bba_evBoxOk 4 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_203 :
    m8a_31bba_evBoxOk 4 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_204 :
    m8a_31bba_evBoxOk 4 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_205 :
    m8a_31bba_evBoxOk 4 ⟨1187, 1191, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_206 :
    m8a_31bba_evBoxOk 4 ⟨1191, 1195, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_207 :
    m8a_31bba_evBoxOk 4 ⟨1195, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_208 :
    m8a_31bba_evBoxOk 4 ⟨1199, 1203, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_209 :
    m8a_31bba_evBoxOk 4 ⟨1203, 1207, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_210 :
    m8a_31bba_evBoxOk 4 ⟨1207, 1211, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_211 :
    m8a_31bba_evBoxOk 4 ⟨1211, 1215, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_212 :
    m8a_31bba_evBoxOk 4 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_213 :
    m8a_31bba_evBoxOk 4 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_214 :
    m8a_31bba_evBoxOk 4 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_215 :
    m8a_31bba_evBoxOk 4 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_216 :
    m8a_31bba_evBoxOk 4 ⟨1223, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_217 :
    m8a_31bba_evBoxOk 4 ⟨1225, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_218 :
    m8a_31bba_evBoxOk 4 ⟨1227, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_219 :
    m8a_31bba_evBoxOk 4 ⟨1229, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_220 :
    m8a_31bba_evBoxOk 4 ⟨1231, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_221 :
    m8a_31bba_evBoxOk 4 ⟨1233, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_222 :
    m8a_31bba_evBoxOk 4 ⟨1235, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_223 :
    m8a_31bba_evBoxOk 4 ⟨1237, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_224 :
    m8a_31bba_evBoxOk 4 ⟨1239, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_225 :
    m8a_31bba_evBoxOk 4 ⟨1241, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_226 :
    m8a_31bba_evBoxOk 4 ⟨1243, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_227 :
    m8a_31bba_evBoxOk 4 ⟨1245, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_228 :
    m8a_31bba_evBoxOk 4 ⟨1247, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_229 :
    m8a_31bba_evBoxOk 4 ⟨1249, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_230 :
    m8a_31bba_evBoxOk 4 ⟨1251, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_231 :
    m8a_31bba_evBoxOk 4 ⟨1253, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_232 :
    m8a_31bba_evBoxOk 4 ⟨1255, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_233 :
    m8a_31bba_evBoxOk 4 ⟨1257, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_234 :
    m8a_31bba_evBoxOk 4 ⟨1259, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_235 :
    m8a_31bba_evBoxOk 4 ⟨1261, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_236 :
    m8a_31bba_evBoxOk 4 ⟨1263, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_237 :
    m8a_31bba_evBoxOk 4 ⟨1265, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_238 :
    m8a_31bba_evBoxOk 4 ⟨1267, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_239 :
    m8a_31bba_evBoxOk 4 ⟨1269, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_240 :
    m8a_31bba_evBoxOk 4 ⟨1271, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_241 :
    m8a_31bba_evBoxOk 4 ⟨1273, 1277, 128, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_242 :
    m8a_31bba_evBoxOk 4 ⟨1277, 1281, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_243 :
    m8a_31bba_evBoxOk 4 ⟨1281, 1285, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_244 :
    m8a_31bba_evBoxOk 4 ⟨1285, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_245 :
    m8a_31bba_evBoxOk 4 ⟨1289, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_246 :
    m8a_31bba_evBoxOk 4 ⟨1293, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_247 :
    m8a_31bba_evBoxOk 4 ⟨1297, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_248 :
    m8a_31bba_evBoxOk 4 ⟨1301, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_249 :
    m8a_31bba_evBoxOk 4 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_250 :
    m8a_31bba_evBoxOk 4 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_251 :
    m8a_31bba_evBoxOk 4 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_252 :
    m8a_31bba_evBoxOk 4 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_253 :
    m8a_31bba_evBoxOk 4 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_254 :
    m8a_31bba_evBoxOk 4 ⟨1325, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_255 :
    m8a_31bba_evBoxOk 4 ⟨1329, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_256 :
    m8a_31bba_evBoxOk 4 ⟨1333, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_257 :
    m8a_31bba_evBoxOk 4 ⟨1337, 1341, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_258 :
    m8a_31bba_evBoxOk 4 ⟨1341, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_259 :
    m8a_31bba_evBoxOk 4 ⟨1349, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_260 :
    m8a_31bba_evBoxOk 4 ⟨1357, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_261 :
    m8a_31bba_evBoxOk 4 ⟨1365, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_262 :
    m8a_31bba_evBoxOk 4 ⟨1373, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_263 :
    m8a_31bba_evBoxOk 4 ⟨1381, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_264 :
    m8a_31bba_evBoxOk 4 ⟨1389, 1397, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_265 :
    m8a_31bba_evBoxOk 4 ⟨1397, 1405, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_266 :
    m8a_31bba_evBoxOk 4 ⟨1405, 1413, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_267 :
    m8a_31bba_evBoxOk 4 ⟨1413, 1421, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_268 :
    m8a_31bba_evBoxOk 4 ⟨1421, 1429, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_269 :
    m8a_31bba_evBoxOk 4 ⟨1429, 1437, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_270 :
    m8a_31bba_evBoxOk 4 ⟨1437, 1445, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_271 :
    m8a_31bba_evBoxOk 4 ⟨1445, 1453, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_272 :
    m8a_31bba_evBoxOk 4 ⟨1453, 1461, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_273 :
    m8a_31bba_evBoxOk 4 ⟨1461, 1469, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_274 :
    m8a_31bba_evBoxOk 4 ⟨1469, 1485, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_275 :
    m8a_31bba_evBoxOk 4 ⟨1485, 1501, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_276 :
    m8a_31bba_evBoxOk 4 ⟨1501, 1517, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_277 :
    m8a_31bba_evBoxOk 4 ⟨1517, 1533, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_278 :
    m8a_31bba_evBoxOk 4 ⟨1533, 1549, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_279 :
    m8a_31bba_evBoxOk 4 ⟨1549, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_280 :
    m8a_31bba_evBoxOk 4 ⟨1565, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_281 :
    m8a_31bba_evBoxOk 4 ⟨1581, 1597, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_282 :
    m8a_31bba_evBoxOk 4 ⟨1597, 1613, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_283 :
    m8a_31bba_evBoxOk 4 ⟨1613, 1629, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_284 :
    m8a_31bba_evBoxOk 4 ⟨1629, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_285 :
    m8a_31bba_evBoxOk 4 ⟨1645, 1661, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_286 :
    m8a_31bba_evBoxOk 4 ⟨1661, 1677, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_287 :
    m8a_31bba_evBoxOk 4 ⟨1677, 1693, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_288 :
    m8a_31bba_evBoxOk 4 ⟨1693, 1709, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_289 :
    m8a_31bba_evBoxOk 4 ⟨1709, 1725, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_290 :
    m8a_31bba_evBoxOk 4 ⟨1725, 1741, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_291 :
    m8a_31bba_evBoxOk 4 ⟨1741, 1773, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_292 :
    m8a_31bba_evBoxOk 4 ⟨1773, 1805, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_293 :
    m8a_31bba_evBoxOk 4 ⟨1805, 1837, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_294 :
    m8a_31bba_evBoxOk 4 ⟨1837, 1869, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_295 :
    m8a_31bba_evBoxOk 4 ⟨1869, 1901, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_296 :
    m8a_31bba_evBoxOk 4 ⟨1901, 1933, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_297 :
    m8a_31bba_evBoxOk 4 ⟨1933, 1965, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_298 :
    m8a_31bba_evBoxOk 4 ⟨1965, 1997, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_299 :
    m8a_31bba_evBoxOk 4 ⟨1997, 2029, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_300 :
    m8a_31bba_evBoxOk 4 ⟨2029, 2061, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_301 :
    m8a_31bba_evBoxOk 4 ⟨2061, 2093, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_302 :
    m8a_31bba_evBoxOk 4 ⟨2093, 2125, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_303 :
    m8a_31bba_evBoxOk 4 ⟨2125, 2157, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_304 :
    m8a_31bba_evBoxOk 4 ⟨2157, 2189, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_305 :
    m8a_31bba_evBoxOk 4 ⟨2189, 2221, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_306 :
    m8a_31bba_evBoxOk 4 ⟨2221, 2253, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_307 :
    m8a_31bba_evBoxOk 4 ⟨2253, 2285, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_308 :
    m8a_31bba_evBoxOk 4 ⟨2285, 2349, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_309 :
    m8a_31bba_evBoxOk 4 ⟨2349, 2413, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_310 :
    m8a_31bba_evBoxOk 4 ⟨2413, 2477, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_311 :
    m8a_31bba_evBoxOk 4 ⟨2477, 2541, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_312 :
    m8a_31bba_evBoxOk 4 ⟨2541, 2605, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_313 :
    m8a_31bba_evBoxOk 4 ⟨2605, 2669, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_314 :
    m8a_31bba_evBoxOk 4 ⟨2669, 2733, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_315 :
    m8a_31bba_evBoxOk 4 ⟨2733, 2797, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_316 :
    m8a_31bba_evBoxOk 4 ⟨2797, 2861, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_317 :
    m8a_31bba_evBoxOk 4 ⟨2861, 2925, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_318 :
    m8a_31bba_evBoxOk 4 ⟨2925, 2989, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_319 :
    m8a_31bba_evBoxOk 4 ⟨2989, 3053, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_320 :
    m8a_31bba_evBoxOk 4 ⟨3053, 3117, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_321 :
    m8a_31bba_evBoxOk 4 ⟨3117, 3181, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_322 :
    m8a_31bba_evBoxOk 4 ⟨3181, 3245, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_323 :
    m8a_31bba_evBoxOk 4 ⟨3245, 3309, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_324 :
    m8a_31bba_evBoxOk 4 ⟨3309, 3373, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_325 :
    m8a_31bba_evBoxOk 4 ⟨3373, 3437, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_326 :
    m8a_31bba_evBoxOk 4 ⟨3437, 3565, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_327 :
    m8a_31bba_evBoxOk 4 ⟨3565, 3693, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_328 :
    m8a_31bba_evBoxOk 4 ⟨3693, 3821, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_329 :
    m8a_31bba_evBoxOk 4 ⟨3821, 3949, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_330 :
    m8a_31bba_evBoxOk 4 ⟨3949, 4077, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_331 :
    m8a_31bba_evBoxOk 4 ⟨4077, 4205, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_332 :
    m8a_31bba_evBoxOk 4 ⟨4205, 4333, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_333 :
    m8a_31bba_evBoxOk 4 ⟨4333, 4461, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_334 :
    m8a_31bba_evBoxOk 4 ⟨4461, 4589, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_335 :
    m8a_31bba_evBoxOk 4 ⟨4589, 4717, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_336 :
    m8a_31bba_evBoxOk 4 ⟨4717, 4845, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_337 :
    m8a_31bba_evBoxOk 4 ⟨4845, 4973, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_338 :
    m8a_31bba_evBoxOk 4 ⟨4973, 5101, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_339 :
    m8a_31bba_evBoxOk 4 ⟨5101, 5229, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_340 :
    m8a_31bba_evBoxOk 4 ⟨5229, 5357, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_341 :
    m8a_31bba_evBoxOk 4 ⟨5357, 5485, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_342 :
    m8a_31bba_evBoxOk 4 ⟨5485, 5613, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_343 :
    m8a_31bba_evBoxOk 4 ⟨5613, 5741, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_344 :
    m8a_31bba_evBoxOk 4 ⟨5741, 5869, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_345 :
    m8a_31bba_evBoxOk 4 ⟨5869, 6125, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_346 :
    m8a_31bba_evBoxOk 4 ⟨6125, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      793 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      5 1 (m8a_31bba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_59 <|
  hr
private theorem m8a_31bba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      903 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      793 128 (m8a_31bba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_119 <|
  hr
private theorem m8a_31bba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      1087 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      903 128 (m8a_31bba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_179 <|
  hr
private theorem m8a_31bba_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      1271 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      1087 128 (m8a_31bba_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_239 <|
  hr
private theorem m8a_31bba_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      2029 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      1271 128 (m8a_31bba_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_299 <|
  hr
private theorem m8a_31bba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      2029 128 m8a_31bba_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_ev4_346 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_31bba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_m11 m8a_31bba_m12 m8a_31bba_m22
      m8a_31bba_m11Col m8a_31bba_m12Col m8a_31bba_m22Col
      m8a_31bba_hsI m8a_31bba_hσI m8a_31bba_heI
      4 48 1
      5 1 m8a_31bba_ev4_boxes = true :=
  m8a_31bba_ev4_ok_s0 <|
  m8a_31bba_ev4_ok_s1 <|
  m8a_31bba_ev4_ok_s2 <|
  m8a_31bba_ev4_ok_s3 <|
  m8a_31bba_ev4_ok_s4 <|
  m8a_31bba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
