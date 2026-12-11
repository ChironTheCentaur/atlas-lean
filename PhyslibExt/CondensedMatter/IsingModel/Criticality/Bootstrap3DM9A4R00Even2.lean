/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4R00Core

/-!
# Mixed Even Chunk 2 for `[0.5165,0.517]x[1.36625,1.367813]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9a4r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4r_00_ev4_0 :
    m9a4r_00_evBoxOk 4 ⟨320, 321, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_1 :
    m9a4r_00_evBoxOk 4 ⟨321, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_2 :
    m9a4r_00_evBoxOk 4 ⟨323, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_3 :
    m9a4r_00_evBoxOk 4 ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_4 :
    m9a4r_00_evBoxOk 4 ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_5 :
    m9a4r_00_evBoxOk 4 ⟨329, 331, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_6 :
    m9a4r_00_evBoxOk 4 ⟨331, 332, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_7 :
    m9a4r_00_evBoxOk 4 ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_8 :
    m9a4r_00_evBoxOk 4 ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_9 :
    m9a4r_00_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_10 :
    m9a4r_00_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_11 :
    m9a4r_00_evBoxOk 4 ⟨336, 337, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_12 :
    m9a4r_00_evBoxOk 4 ⟨337, 338, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_13 :
    m9a4r_00_evBoxOk 4 ⟨676, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_14 :
    m9a4r_00_evBoxOk 4 ⟨677, 678, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_15 :
    m9a4r_00_evBoxOk 4 ⟨678, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_16 :
    m9a4r_00_evBoxOk 4 ⟨679, 680, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_17 :
    m9a4r_00_evBoxOk 4 ⟨680, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_18 :
    m9a4r_00_evBoxOk 4 ⟨681, 682, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_19 :
    m9a4r_00_evBoxOk 4 ⟨682, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_20 :
    m9a4r_00_evBoxOk 4 ⟨683, 684, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_21 :
    m9a4r_00_evBoxOk 4 ⟨684, 685, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_22 :
    m9a4r_00_evBoxOk 4 ⟨685, 686, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_23 :
    m9a4r_00_evBoxOk 4 ⟨686, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_24 :
    m9a4r_00_evBoxOk 4 ⟨687, 688, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_25 :
    m9a4r_00_evBoxOk 4 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_26 :
    m9a4r_00_evBoxOk 4 ⟨689, 691, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_27 :
    m9a4r_00_evBoxOk 4 ⟨691, 693, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_28 :
    m9a4r_00_evBoxOk 4 ⟨693, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_29 :
    m9a4r_00_evBoxOk 4 ⟨695, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_30 :
    m9a4r_00_evBoxOk 4 ⟨697, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_31 :
    m9a4r_00_evBoxOk 4 ⟨699, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_32 :
    m9a4r_00_evBoxOk 4 ⟨701, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_33 :
    m9a4r_00_evBoxOk 4 ⟨703, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_34 :
    m9a4r_00_evBoxOk 4 ⟨705, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_35 :
    m9a4r_00_evBoxOk 4 ⟨707, 709, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_36 :
    m9a4r_00_evBoxOk 4 ⟨709, 711, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_37 :
    m9a4r_00_evBoxOk 4 ⟨711, 715, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_38 :
    m9a4r_00_evBoxOk 4 ⟨715, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_39 :
    m9a4r_00_evBoxOk 4 ⟨719, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_40 :
    m9a4r_00_evBoxOk 4 ⟨723, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_41 :
    m9a4r_00_evBoxOk 4 ⟨727, 731, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_42 :
    m9a4r_00_evBoxOk 4 ⟨731, 735, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_43 :
    m9a4r_00_evBoxOk 4 ⟨735, 739, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_44 :
    m9a4r_00_evBoxOk 4 ⟨739, 743, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_45 :
    m9a4r_00_evBoxOk 4 ⟨743, 747, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_46 :
    m9a4r_00_evBoxOk 4 ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_47 :
    m9a4r_00_evBoxOk 4 ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_48 :
    m9a4r_00_evBoxOk 4 ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_49 :
    m9a4r_00_evBoxOk 4 ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_50 :
    m9a4r_00_evBoxOk 4 ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_51 :
    m9a4r_00_evBoxOk 4 ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_52 :
    m9a4r_00_evBoxOk 4 ⟨771, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_53 :
    m9a4r_00_evBoxOk 4 ⟨775, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_54 :
    m9a4r_00_evBoxOk 4 ⟨779, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_55 :
    m9a4r_00_evBoxOk 4 ⟨783, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_56 :
    m9a4r_00_evBoxOk 4 ⟨787, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_57 :
    m9a4r_00_evBoxOk 4 ⟨791, 795, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_58 :
    m9a4r_00_evBoxOk 4 ⟨795, 799, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_59 :
    m9a4r_00_evBoxOk 4 ⟨799, 803, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_60 :
    m9a4r_00_evBoxOk 4 ⟨803, 807, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_61 :
    m9a4r_00_evBoxOk 4 ⟨807, 811, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_62 :
    m9a4r_00_evBoxOk 4 ⟨811, 815, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_63 :
    m9a4r_00_evBoxOk 4 ⟨815, 819, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_64 :
    m9a4r_00_evBoxOk 4 ⟨819, 823, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_65 :
    m9a4r_00_evBoxOk 4 ⟨823, 827, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_66 :
    m9a4r_00_evBoxOk 4 ⟨827, 831, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_67 :
    m9a4r_00_evBoxOk 4 ⟨831, 833, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_68 :
    m9a4r_00_evBoxOk 4 ⟨833, 835, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_69 :
    m9a4r_00_evBoxOk 4 ⟨835, 837, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_70 :
    m9a4r_00_evBoxOk 4 ⟨837, 839, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_71 :
    m9a4r_00_evBoxOk 4 ⟨839, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_72 :
    m9a4r_00_evBoxOk 4 ⟨841, 843, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_73 :
    m9a4r_00_evBoxOk 4 ⟨843, 845, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_74 :
    m9a4r_00_evBoxOk 4 ⟨845, 847, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_75 :
    m9a4r_00_evBoxOk 4 ⟨847, 849, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_76 :
    m9a4r_00_evBoxOk 4 ⟨849, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_77 :
    m9a4r_00_evBoxOk 4 ⟨851, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_78 :
    m9a4r_00_evBoxOk 4 ⟨853, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_79 :
    m9a4r_00_evBoxOk 4 ⟨855, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_80 :
    m9a4r_00_evBoxOk 4 ⟨857, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_81 :
    m9a4r_00_evBoxOk 4 ⟨859, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_82 :
    m9a4r_00_evBoxOk 4 ⟨861, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_83 :
    m9a4r_00_evBoxOk 4 ⟨863, 865, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_84 :
    m9a4r_00_evBoxOk 4 ⟨865, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_85 :
    m9a4r_00_evBoxOk 4 ⟨867, 869, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_86 :
    m9a4r_00_evBoxOk 4 ⟨869, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_87 :
    m9a4r_00_evBoxOk 4 ⟨871, 873, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_88 :
    m9a4r_00_evBoxOk 4 ⟨873, 875, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_89 :
    m9a4r_00_evBoxOk 4 ⟨875, 877, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_90 :
    m9a4r_00_evBoxOk 4 ⟨877, 879, 128, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_91 :
    m9a4r_00_evBoxOk 4 ⟨879, 880, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_92 :
    m9a4r_00_evBoxOk 4 ⟨880, 881, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_93 :
    m9a4r_00_evBoxOk 4 ⟨881, 882, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_94 :
    m9a4r_00_evBoxOk 4 ⟨882, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_95 :
    m9a4r_00_evBoxOk 4 ⟨883, 884, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_96 :
    m9a4r_00_evBoxOk 4 ⟨884, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_97 :
    m9a4r_00_evBoxOk 4 ⟨885, 886, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_98 :
    m9a4r_00_evBoxOk 4 ⟨886, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_99 :
    m9a4r_00_evBoxOk 4 ⟨887, 888, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_100 :
    m9a4r_00_evBoxOk 4 ⟨888, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_101 :
    m9a4r_00_evBoxOk 4 ⟨889, 890, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_102 :
    m9a4r_00_evBoxOk 4 ⟨890, 891, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_103 :
    m9a4r_00_evBoxOk 4 ⟨891, 892, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_104 :
    m9a4r_00_evBoxOk 4 ⟨892, 893, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_105 :
    m9a4r_00_evBoxOk 4 ⟨893, 894, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_106 :
    m9a4r_00_evBoxOk 4 ⟨894, 895, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_107 :
    m9a4r_00_evBoxOk 4 ⟨895, 896, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_108 :
    m9a4r_00_evBoxOk 4 ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_109 :
    m9a4r_00_evBoxOk 4 ⟨897, 898, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_110 :
    m9a4r_00_evBoxOk 4 ⟨898, 899, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_111 :
    m9a4r_00_evBoxOk 4 ⟨899, 900, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_112 :
    m9a4r_00_evBoxOk 4 ⟨900, 901, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_113 :
    m9a4r_00_evBoxOk 4 ⟨901, 902, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_114 :
    m9a4r_00_evBoxOk 4 ⟨902, 903, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_115 :
    m9a4r_00_evBoxOk 4 ⟨903, 904, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_116 :
    m9a4r_00_evBoxOk 4 ⟨904, 905, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_117 :
    m9a4r_00_evBoxOk 4 ⟨905, 906, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_118 :
    m9a4r_00_evBoxOk 4 ⟨906, 907, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_119 :
    m9a4r_00_evBoxOk 4 ⟨907, 908, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_120 :
    m9a4r_00_evBoxOk 4 ⟨908, 909, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_121 :
    m9a4r_00_evBoxOk 4 ⟨909, 910, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_122 :
    m9a4r_00_evBoxOk 4 ⟨910, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_123 :
    m9a4r_00_evBoxOk 4 ⟨911, 912, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_124 :
    m9a4r_00_evBoxOk 4 ⟨912, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_125 :
    m9a4r_00_evBoxOk 4 ⟨913, 914, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_126 :
    m9a4r_00_evBoxOk 4 ⟨914, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_127 :
    m9a4r_00_evBoxOk 4 ⟨915, 916, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_128 :
    m9a4r_00_evBoxOk 4 ⟨916, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_129 :
    m9a4r_00_evBoxOk 4 ⟨917, 918, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_130 :
    m9a4r_00_evBoxOk 4 ⟨918, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_131 :
    m9a4r_00_evBoxOk 4 ⟨919, 920, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_132 :
    m9a4r_00_evBoxOk 4 ⟨920, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_133 :
    m9a4r_00_evBoxOk 4 ⟨921, 922, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_134 :
    m9a4r_00_evBoxOk 4 ⟨922, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_135 :
    m9a4r_00_evBoxOk 4 ⟨923, 924, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_136 :
    m9a4r_00_evBoxOk 4 ⟨924, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_137 :
    m9a4r_00_evBoxOk 4 ⟨925, 927, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_138 :
    m9a4r_00_evBoxOk 4 ⟨927, 929, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_139 :
    m9a4r_00_evBoxOk 4 ⟨929, 931, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_140 :
    m9a4r_00_evBoxOk 4 ⟨931, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_141 :
    m9a4r_00_evBoxOk 4 ⟨933, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_142 :
    m9a4r_00_evBoxOk 4 ⟨935, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_143 :
    m9a4r_00_evBoxOk 4 ⟨937, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_144 :
    m9a4r_00_evBoxOk 4 ⟨939, 941, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_145 :
    m9a4r_00_evBoxOk 4 ⟨941, 943, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_146 :
    m9a4r_00_evBoxOk 4 ⟨943, 945, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_147 :
    m9a4r_00_evBoxOk 4 ⟨945, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_148 :
    m9a4r_00_evBoxOk 4 ⟨947, 949, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_149 :
    m9a4r_00_evBoxOk 4 ⟨949, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_150 :
    m9a4r_00_evBoxOk 4 ⟨951, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_151 :
    m9a4r_00_evBoxOk 4 ⟨953, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_152 :
    m9a4r_00_evBoxOk 4 ⟨955, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_153 :
    m9a4r_00_evBoxOk 4 ⟨957, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_154 :
    m9a4r_00_evBoxOk 4 ⟨959, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_155 :
    m9a4r_00_evBoxOk 4 ⟨961, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_156 :
    m9a4r_00_evBoxOk 4 ⟨963, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_157 :
    m9a4r_00_evBoxOk 4 ⟨965, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_158 :
    m9a4r_00_evBoxOk 4 ⟨967, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_159 :
    m9a4r_00_evBoxOk 4 ⟨969, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_160 :
    m9a4r_00_evBoxOk 4 ⟨971, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_161 :
    m9a4r_00_evBoxOk 4 ⟨973, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_162 :
    m9a4r_00_evBoxOk 4 ⟨975, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_163 :
    m9a4r_00_evBoxOk 4 ⟨977, 979, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_164 :
    m9a4r_00_evBoxOk 4 ⟨979, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_165 :
    m9a4r_00_evBoxOk 4 ⟨981, 983, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_166 :
    m9a4r_00_evBoxOk 4 ⟨983, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_167 :
    m9a4r_00_evBoxOk 4 ⟨985, 987, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_168 :
    m9a4r_00_evBoxOk 4 ⟨987, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_169 :
    m9a4r_00_evBoxOk 4 ⟨989, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_170 :
    m9a4r_00_evBoxOk 4 ⟨991, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_171 :
    m9a4r_00_evBoxOk 4 ⟨993, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_172 :
    m9a4r_00_evBoxOk 4 ⟨995, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_173 :
    m9a4r_00_evBoxOk 4 ⟨997, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_174 :
    m9a4r_00_evBoxOk 4 ⟨999, 1001, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_175 :
    m9a4r_00_evBoxOk 4 ⟨1001, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_176 :
    m9a4r_00_evBoxOk 4 ⟨1003, 1005, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_177 :
    m9a4r_00_evBoxOk 4 ⟨1005, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_178 :
    m9a4r_00_evBoxOk 4 ⟨1007, 1011, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_179 :
    m9a4r_00_evBoxOk 4 ⟨1011, 1015, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_180 :
    m9a4r_00_evBoxOk 4 ⟨1015, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_181 :
    m9a4r_00_evBoxOk 4 ⟨1019, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_182 :
    m9a4r_00_evBoxOk 4 ⟨1023, 1027, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_183 :
    m9a4r_00_evBoxOk 4 ⟨1027, 1031, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_184 :
    m9a4r_00_evBoxOk 4 ⟨1031, 1035, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_185 :
    m9a4r_00_evBoxOk 4 ⟨1035, 1039, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_186 :
    m9a4r_00_evBoxOk 4 ⟨1039, 1043, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_187 :
    m9a4r_00_evBoxOk 4 ⟨1043, 1047, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_188 :
    m9a4r_00_evBoxOk 4 ⟨1047, 1051, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_189 :
    m9a4r_00_evBoxOk 4 ⟨1051, 1055, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_190 :
    m9a4r_00_evBoxOk 4 ⟨1055, 1059, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_191 :
    m9a4r_00_evBoxOk 4 ⟨1059, 1063, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_192 :
    m9a4r_00_evBoxOk 4 ⟨1063, 1067, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_193 :
    m9a4r_00_evBoxOk 4 ⟨1067, 1071, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_194 :
    m9a4r_00_evBoxOk 4 ⟨1071, 1075, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_195 :
    m9a4r_00_evBoxOk 4 ⟨1075, 1079, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_196 :
    m9a4r_00_evBoxOk 4 ⟨1079, 1083, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_197 :
    m9a4r_00_evBoxOk 4 ⟨1083, 1087, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_198 :
    m9a4r_00_evBoxOk 4 ⟨1087, 1091, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_199 :
    m9a4r_00_evBoxOk 4 ⟨1091, 1095, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_200 :
    m9a4r_00_evBoxOk 4 ⟨1095, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_201 :
    m9a4r_00_evBoxOk 4 ⟨1099, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_202 :
    m9a4r_00_evBoxOk 4 ⟨1103, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_203 :
    m9a4r_00_evBoxOk 4 ⟨1107, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_204 :
    m9a4r_00_evBoxOk 4 ⟨1111, 1115, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_205 :
    m9a4r_00_evBoxOk 4 ⟨1115, 1119, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_206 :
    m9a4r_00_evBoxOk 4 ⟨1119, 1123, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_207 :
    m9a4r_00_evBoxOk 4 ⟨1123, 1127, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_208 :
    m9a4r_00_evBoxOk 4 ⟨1127, 1131, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_209 :
    m9a4r_00_evBoxOk 4 ⟨1131, 1135, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_210 :
    m9a4r_00_evBoxOk 4 ⟨1135, 1139, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_211 :
    m9a4r_00_evBoxOk 4 ⟨1139, 1143, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_212 :
    m9a4r_00_evBoxOk 4 ⟨1143, 1147, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_213 :
    m9a4r_00_evBoxOk 4 ⟨1147, 1151, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_214 :
    m9a4r_00_evBoxOk 4 ⟨1151, 1155, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_215 :
    m9a4r_00_evBoxOk 4 ⟨1155, 1159, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_216 :
    m9a4r_00_evBoxOk 4 ⟨1159, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_217 :
    m9a4r_00_evBoxOk 4 ⟨1161, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_218 :
    m9a4r_00_evBoxOk 4 ⟨1163, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_219 :
    m9a4r_00_evBoxOk 4 ⟨1165, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_220 :
    m9a4r_00_evBoxOk 4 ⟨1167, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_221 :
    m9a4r_00_evBoxOk 4 ⟨1169, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_222 :
    m9a4r_00_evBoxOk 4 ⟨1171, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_223 :
    m9a4r_00_evBoxOk 4 ⟨1173, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_224 :
    m9a4r_00_evBoxOk 4 ⟨1175, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_225 :
    m9a4r_00_evBoxOk 4 ⟨1177, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_226 :
    m9a4r_00_evBoxOk 4 ⟨1179, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_227 :
    m9a4r_00_evBoxOk 4 ⟨1181, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_228 :
    m9a4r_00_evBoxOk 4 ⟨1183, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_229 :
    m9a4r_00_evBoxOk 4 ⟨1185, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_230 :
    m9a4r_00_evBoxOk 4 ⟨1187, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_231 :
    m9a4r_00_evBoxOk 4 ⟨1189, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_232 :
    m9a4r_00_evBoxOk 4 ⟨1191, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_233 :
    m9a4r_00_evBoxOk 4 ⟨1193, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_234 :
    m9a4r_00_evBoxOk 4 ⟨1195, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_235 :
    m9a4r_00_evBoxOk 4 ⟨1197, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_236 :
    m9a4r_00_evBoxOk 4 ⟨1199, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_237 :
    m9a4r_00_evBoxOk 4 ⟨1201, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_238 :
    m9a4r_00_evBoxOk 4 ⟨1203, 1205, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_239 :
    m9a4r_00_evBoxOk 4 ⟨1205, 1207, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_240 :
    m9a4r_00_evBoxOk 4 ⟨1207, 1209, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_241 :
    m9a4r_00_evBoxOk 4 ⟨1209, 1211, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_242 :
    m9a4r_00_evBoxOk 4 ⟨1211, 1213, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_243 :
    m9a4r_00_evBoxOk 4 ⟨1213, 1215, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_244 :
    m9a4r_00_evBoxOk 4 ⟨1215, 1217, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_245 :
    m9a4r_00_evBoxOk 4 ⟨1217, 1219, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_246 :
    m9a4r_00_evBoxOk 4 ⟨1219, 1221, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_247 :
    m9a4r_00_evBoxOk 4 ⟨1221, 1223, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_248 :
    m9a4r_00_evBoxOk 4 ⟨1223, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_249 :
    m9a4r_00_evBoxOk 4 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_250 :
    m9a4r_00_evBoxOk 4 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_251 :
    m9a4r_00_evBoxOk 4 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_252 :
    m9a4r_00_evBoxOk 4 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_253 :
    m9a4r_00_evBoxOk 4 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_254 :
    m9a4r_00_evBoxOk 4 ⟨1235, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_255 :
    m9a4r_00_evBoxOk 4 ⟨1237, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_256 :
    m9a4r_00_evBoxOk 4 ⟨1239, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_257 :
    m9a4r_00_evBoxOk 4 ⟨1241, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_258 :
    m9a4r_00_evBoxOk 4 ⟨1243, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_259 :
    m9a4r_00_evBoxOk 4 ⟨1245, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_260 :
    m9a4r_00_evBoxOk 4 ⟨1247, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_261 :
    m9a4r_00_evBoxOk 4 ⟨1249, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_262 :
    m9a4r_00_evBoxOk 4 ⟨1251, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_263 :
    m9a4r_00_evBoxOk 4 ⟨1253, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_264 :
    m9a4r_00_evBoxOk 4 ⟨1255, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_265 :
    m9a4r_00_evBoxOk 4 ⟨1257, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_266 :
    m9a4r_00_evBoxOk 4 ⟨1259, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_267 :
    m9a4r_00_evBoxOk 4 ⟨1261, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_268 :
    m9a4r_00_evBoxOk 4 ⟨1263, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_269 :
    m9a4r_00_evBoxOk 4 ⟨1265, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_270 :
    m9a4r_00_evBoxOk 4 ⟨1267, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_271 :
    m9a4r_00_evBoxOk 4 ⟨1269, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_272 :
    m9a4r_00_evBoxOk 4 ⟨1271, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_273 :
    m9a4r_00_evBoxOk 4 ⟨1273, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_274 :
    m9a4r_00_evBoxOk 4 ⟨1275, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_275 :
    m9a4r_00_evBoxOk 4 ⟨1277, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_276 :
    m9a4r_00_evBoxOk 4 ⟨1279, 1281, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_277 :
    m9a4r_00_evBoxOk 4 ⟨1281, 1283, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_278 :
    m9a4r_00_evBoxOk 4 ⟨1283, 1285, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_279 :
    m9a4r_00_evBoxOk 4 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_280 :
    m9a4r_00_evBoxOk 4 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_281 :
    m9a4r_00_evBoxOk 4 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_282 :
    m9a4r_00_evBoxOk 4 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_283 :
    m9a4r_00_evBoxOk 4 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_284 :
    m9a4r_00_evBoxOk 4 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_285 :
    m9a4r_00_evBoxOk 4 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_286 :
    m9a4r_00_evBoxOk 4 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_287 :
    m9a4r_00_evBoxOk 4 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_288 :
    m9a4r_00_evBoxOk 4 ⟨1303, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_289 :
    m9a4r_00_evBoxOk 4 ⟨1305, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_290 :
    m9a4r_00_evBoxOk 4 ⟨1307, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_291 :
    m9a4r_00_evBoxOk 4 ⟨1309, 1313, 128, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_292 :
    m9a4r_00_evBoxOk 4 ⟨1313, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_293 :
    m9a4r_00_evBoxOk 4 ⟨1317, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_294 :
    m9a4r_00_evBoxOk 4 ⟨1321, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_295 :
    m9a4r_00_evBoxOk 4 ⟨1325, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_296 :
    m9a4r_00_evBoxOk 4 ⟨1329, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_297 :
    m9a4r_00_evBoxOk 4 ⟨1333, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_298 :
    m9a4r_00_evBoxOk 4 ⟨1337, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_299 :
    m9a4r_00_evBoxOk 4 ⟨1341, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_300 :
    m9a4r_00_evBoxOk 4 ⟨1345, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_301 :
    m9a4r_00_evBoxOk 4 ⟨1349, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_302 :
    m9a4r_00_evBoxOk 4 ⟨1353, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_303 :
    m9a4r_00_evBoxOk 4 ⟨1357, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_304 :
    m9a4r_00_evBoxOk 4 ⟨1361, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_305 :
    m9a4r_00_evBoxOk 4 ⟨1365, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_306 :
    m9a4r_00_evBoxOk 4 ⟨1369, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_307 :
    m9a4r_00_evBoxOk 4 ⟨1373, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_308 :
    m9a4r_00_evBoxOk 4 ⟨1377, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_309 :
    m9a4r_00_evBoxOk 4 ⟨1381, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_310 :
    m9a4r_00_evBoxOk 4 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_311 :
    m9a4r_00_evBoxOk 4 ⟨1389, 1393, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_312 :
    m9a4r_00_evBoxOk 4 ⟨1393, 1397, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_313 :
    m9a4r_00_evBoxOk 4 ⟨1397, 1401, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_314 :
    m9a4r_00_evBoxOk 4 ⟨1401, 1409, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_315 :
    m9a4r_00_evBoxOk 4 ⟨1409, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_316 :
    m9a4r_00_evBoxOk 4 ⟨1417, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_317 :
    m9a4r_00_evBoxOk 4 ⟨1425, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_318 :
    m9a4r_00_evBoxOk 4 ⟨1433, 1441, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_319 :
    m9a4r_00_evBoxOk 4 ⟨1441, 1449, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_320 :
    m9a4r_00_evBoxOk 4 ⟨1449, 1457, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_321 :
    m9a4r_00_evBoxOk 4 ⟨1457, 1465, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_322 :
    m9a4r_00_evBoxOk 4 ⟨1465, 1473, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_323 :
    m9a4r_00_evBoxOk 4 ⟨1473, 1481, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_324 :
    m9a4r_00_evBoxOk 4 ⟨1481, 1489, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_325 :
    m9a4r_00_evBoxOk 4 ⟨1489, 1497, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_326 :
    m9a4r_00_evBoxOk 4 ⟨1497, 1505, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_327 :
    m9a4r_00_evBoxOk 4 ⟨1505, 1513, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_328 :
    m9a4r_00_evBoxOk 4 ⟨1513, 1521, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_329 :
    m9a4r_00_evBoxOk 4 ⟨1521, 1529, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_330 :
    m9a4r_00_evBoxOk 4 ⟨1529, 1537, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_331 :
    m9a4r_00_evBoxOk 4 ⟨1537, 1545, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_332 :
    m9a4r_00_evBoxOk 4 ⟨1545, 1553, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_333 :
    m9a4r_00_evBoxOk 4 ⟨1553, 1561, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_334 :
    m9a4r_00_evBoxOk 4 ⟨1561, 1569, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_335 :
    m9a4r_00_evBoxOk 4 ⟨1569, 1577, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_336 :
    m9a4r_00_evBoxOk 4 ⟨1577, 1593, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_337 :
    m9a4r_00_evBoxOk 4 ⟨1593, 1609, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_338 :
    m9a4r_00_evBoxOk 4 ⟨1609, 1625, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_339 :
    m9a4r_00_evBoxOk 4 ⟨1625, 1641, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_340 :
    m9a4r_00_evBoxOk 4 ⟨1641, 1657, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_341 :
    m9a4r_00_evBoxOk 4 ⟨1657, 1673, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_342 :
    m9a4r_00_evBoxOk 4 ⟨1673, 1689, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_343 :
    m9a4r_00_evBoxOk 4 ⟨1689, 1705, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_344 :
    m9a4r_00_evBoxOk 4 ⟨1705, 1721, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_345 :
    m9a4r_00_evBoxOk 4 ⟨1721, 1737, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_346 :
    m9a4r_00_evBoxOk 4 ⟨1737, 1753, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_347 :
    m9a4r_00_evBoxOk 4 ⟨1753, 1769, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_348 :
    m9a4r_00_evBoxOk 4 ⟨1769, 1785, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_349 :
    m9a4r_00_evBoxOk 4 ⟨1785, 1801, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_350 :
    m9a4r_00_evBoxOk 4 ⟨1801, 1817, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_351 :
    m9a4r_00_evBoxOk 4 ⟨1817, 1833, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_352 :
    m9a4r_00_evBoxOk 4 ⟨1833, 1849, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_353 :
    m9a4r_00_evBoxOk 4 ⟨1849, 1865, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_354 :
    m9a4r_00_evBoxOk 4 ⟨1865, 1881, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_355 :
    m9a4r_00_evBoxOk 4 ⟨1881, 1897, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_356 :
    m9a4r_00_evBoxOk 4 ⟨1897, 1913, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_357 :
    m9a4r_00_evBoxOk 4 ⟨1913, 1945, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_358 :
    m9a4r_00_evBoxOk 4 ⟨1945, 1977, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_359 :
    m9a4r_00_evBoxOk 4 ⟨1977, 2009, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_360 :
    m9a4r_00_evBoxOk 4 ⟨2009, 2041, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_361 :
    m9a4r_00_evBoxOk 4 ⟨2041, 2073, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_362 :
    m9a4r_00_evBoxOk 4 ⟨2073, 2105, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_363 :
    m9a4r_00_evBoxOk 4 ⟨2105, 2137, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_364 :
    m9a4r_00_evBoxOk 4 ⟨2137, 2169, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_365 :
    m9a4r_00_evBoxOk 4 ⟨2169, 2201, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_366 :
    m9a4r_00_evBoxOk 4 ⟨2201, 2233, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_367 :
    m9a4r_00_evBoxOk 4 ⟨2233, 2265, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_368 :
    m9a4r_00_evBoxOk 4 ⟨2265, 2297, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_369 :
    m9a4r_00_evBoxOk 4 ⟨2297, 2329, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_370 :
    m9a4r_00_evBoxOk 4 ⟨2329, 2361, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_371 :
    m9a4r_00_evBoxOk 4 ⟨2361, 2393, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_372 :
    m9a4r_00_evBoxOk 4 ⟨2393, 2425, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_373 :
    m9a4r_00_evBoxOk 4 ⟨2425, 2457, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_374 :
    m9a4r_00_evBoxOk 4 ⟨2457, 2489, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_375 :
    m9a4r_00_evBoxOk 4 ⟨2489, 2521, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_376 :
    m9a4r_00_evBoxOk 4 ⟨2521, 2553, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_377 :
    m9a4r_00_evBoxOk 4 ⟨2553, 2617, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_378 :
    m9a4r_00_evBoxOk 4 ⟨2617, 2681, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_379 :
    m9a4r_00_evBoxOk 4 ⟨2681, 2745, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_380 :
    m9a4r_00_evBoxOk 4 ⟨2745, 2809, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_381 :
    m9a4r_00_evBoxOk 4 ⟨2809, 2873, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_382 :
    m9a4r_00_evBoxOk 4 ⟨2873, 2937, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_383 :
    m9a4r_00_evBoxOk 4 ⟨2937, 3001, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_384 :
    m9a4r_00_evBoxOk 4 ⟨3001, 3065, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_385 :
    m9a4r_00_evBoxOk 4 ⟨3065, 3129, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_386 :
    m9a4r_00_evBoxOk 4 ⟨3129, 3193, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_387 :
    m9a4r_00_evBoxOk 4 ⟨3193, 3257, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_388 :
    m9a4r_00_evBoxOk 4 ⟨3257, 3321, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_389 :
    m9a4r_00_evBoxOk 4 ⟨3321, 3385, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_390 :
    m9a4r_00_evBoxOk 4 ⟨3385, 3449, 128, 11, 5, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_391 :
    m9a4r_00_evBoxOk 4 ⟨3449, 3513, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_392 :
    m9a4r_00_evBoxOk 4 ⟨3513, 3577, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_393 :
    m9a4r_00_evBoxOk 4 ⟨3577, 3641, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_394 :
    m9a4r_00_evBoxOk 4 ⟨3641, 3705, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_395 :
    m9a4r_00_evBoxOk 4 ⟨3705, 3769, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_396 :
    m9a4r_00_evBoxOk 4 ⟨3769, 3833, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_397 :
    m9a4r_00_evBoxOk 4 ⟨3833, 3961, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_398 :
    m9a4r_00_evBoxOk 4 ⟨3961, 4089, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_399 :
    m9a4r_00_evBoxOk 4 ⟨4089, 4217, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_400 :
    m9a4r_00_evBoxOk 4 ⟨4217, 4345, 128, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_401 :
    m9a4r_00_evBoxOk 4 ⟨4345, 4473, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_402 :
    m9a4r_00_evBoxOk 4 ⟨4473, 4601, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_403 :
    m9a4r_00_evBoxOk 4 ⟨4601, 4729, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_404 :
    m9a4r_00_evBoxOk 4 ⟨4729, 4857, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_405 :
    m9a4r_00_evBoxOk 4 ⟨4857, 4985, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_406 :
    m9a4r_00_evBoxOk 4 ⟨4985, 5113, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_407 :
    m9a4r_00_evBoxOk 4 ⟨5113, 5241, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_408 :
    m9a4r_00_evBoxOk 4 ⟨5241, 5369, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_409 :
    m9a4r_00_evBoxOk 4 ⟨5369, 5497, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_410 :
    m9a4r_00_evBoxOk 4 ⟨5497, 5625, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_411 :
    m9a4r_00_evBoxOk 4 ⟨5625, 5753, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_412 :
    m9a4r_00_evBoxOk 4 ⟨5753, 5881, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_413 :
    m9a4r_00_evBoxOk 4 ⟨5881, 6009, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_414 :
    m9a4r_00_evBoxOk 4 ⟨6009, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      803 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      5 1 (m9a4r_00_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_59 <|
  hr
private theorem m9a4r_00_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      908 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      803 128 (m9a4r_00_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_119 <|
  hr
private theorem m9a4r_00_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      1015 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      908 128 (m9a4r_00_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_179 <|
  hr
private theorem m9a4r_00_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      1207 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      1015 128 (m9a4r_00_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_239 <|
  hr
private theorem m9a4r_00_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      1345 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      1207 128 (m9a4r_00_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_299 <|
  hr
private theorem m9a4r_00_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      2009 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      1345 128 (m9a4r_00_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_359 <|
  hr
private theorem m9a4r_00_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      2009 128 m9a4r_00_ev4_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev4_414 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9a4r_00_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      4 48 1
      5 1 m9a4r_00_ev4_boxes = true :=
  m9a4r_00_ev4_ok_s0 <|
  m9a4r_00_ev4_ok_s1 <|
  m9a4r_00_ev4_ok_s2 <|
  m9a4r_00_ev4_ok_s3 <|
  m9a4r_00_ev4_ok_s4 <|
  m9a4r_00_ev4_ok_s5 <|
  m9a4r_00_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
