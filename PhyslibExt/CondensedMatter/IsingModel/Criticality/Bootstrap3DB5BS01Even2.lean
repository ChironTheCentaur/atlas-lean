/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS01Core

/-!
# Mixed Even Chunk 2 for `[0.5177,0.5184]x[1.3915,1.392]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b5bs_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bs_01_ev4_0 :
    b5bs_01_evBoxOk 4 ⟨640, 641, 128, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_1 :
    b5bs_01_evBoxOk 4 ⟨641, 642, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_2 :
    b5bs_01_evBoxOk 4 ⟨321, 322, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_3 :
    b5bs_01_evBoxOk 4 ⟨322, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_4 :
    b5bs_01_evBoxOk 4 ⟨323, 324, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_5 :
    b5bs_01_evBoxOk 4 ⟨324, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_6 :
    b5bs_01_evBoxOk 4 ⟨325, 326, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_7 :
    b5bs_01_evBoxOk 4 ⟨326, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_8 :
    b5bs_01_evBoxOk 4 ⟨327, 328, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_9 :
    b5bs_01_evBoxOk 4 ⟨328, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_10 :
    b5bs_01_evBoxOk 4 ⟨329, 330, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_11 :
    b5bs_01_evBoxOk 4 ⟨330, 331, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_12 :
    b5bs_01_evBoxOk 4 ⟨331, 332, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_13 :
    b5bs_01_evBoxOk 4 ⟨332, 333, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_14 :
    b5bs_01_evBoxOk 4 ⟨333, 334, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_15 :
    b5bs_01_evBoxOk 4 ⟨668, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_16 :
    b5bs_01_evBoxOk 4 ⟨669, 670, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_17 :
    b5bs_01_evBoxOk 4 ⟨670, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_18 :
    b5bs_01_evBoxOk 4 ⟨671, 672, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_19 :
    b5bs_01_evBoxOk 4 ⟨672, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_20 :
    b5bs_01_evBoxOk 4 ⟨673, 674, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_21 :
    b5bs_01_evBoxOk 4 ⟨674, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_22 :
    b5bs_01_evBoxOk 4 ⟨675, 676, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_23 :
    b5bs_01_evBoxOk 4 ⟨676, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_24 :
    b5bs_01_evBoxOk 4 ⟨677, 678, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_25 :
    b5bs_01_evBoxOk 4 ⟨678, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_26 :
    b5bs_01_evBoxOk 4 ⟨679, 680, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_27 :
    b5bs_01_evBoxOk 4 ⟨680, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_28 :
    b5bs_01_evBoxOk 4 ⟨681, 682, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_29 :
    b5bs_01_evBoxOk 4 ⟨682, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_30 :
    b5bs_01_evBoxOk 4 ⟨683, 684, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_31 :
    b5bs_01_evBoxOk 4 ⟨684, 685, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_32 :
    b5bs_01_evBoxOk 4 ⟨685, 686, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_33 :
    b5bs_01_evBoxOk 4 ⟨686, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_34 :
    b5bs_01_evBoxOk 4 ⟨687, 688, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_35 :
    b5bs_01_evBoxOk 4 ⟨688, 689, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_36 :
    b5bs_01_evBoxOk 4 ⟨689, 690, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_37 :
    b5bs_01_evBoxOk 4 ⟨690, 691, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_38 :
    b5bs_01_evBoxOk 4 ⟨691, 692, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_39 :
    b5bs_01_evBoxOk 4 ⟨692, 693, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_40 :
    b5bs_01_evBoxOk 4 ⟨693, 694, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_41 :
    b5bs_01_evBoxOk 4 ⟨694, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_42 :
    b5bs_01_evBoxOk 4 ⟨695, 696, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_43 :
    b5bs_01_evBoxOk 4 ⟨696, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_44 :
    b5bs_01_evBoxOk 4 ⟨697, 698, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_45 :
    b5bs_01_evBoxOk 4 ⟨698, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_46 :
    b5bs_01_evBoxOk 4 ⟨699, 700, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_47 :
    b5bs_01_evBoxOk 4 ⟨700, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_48 :
    b5bs_01_evBoxOk 4 ⟨701, 702, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_49 :
    b5bs_01_evBoxOk 4 ⟨702, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_50 :
    b5bs_01_evBoxOk 4 ⟨703, 704, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_51 :
    b5bs_01_evBoxOk 4 ⟨704, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_52 :
    b5bs_01_evBoxOk 4 ⟨705, 706, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_53 :
    b5bs_01_evBoxOk 4 ⟨706, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_54 :
    b5bs_01_evBoxOk 4 ⟨707, 709, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_55 :
    b5bs_01_evBoxOk 4 ⟨709, 711, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_56 :
    b5bs_01_evBoxOk 4 ⟨711, 713, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_57 :
    b5bs_01_evBoxOk 4 ⟨713, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_58 :
    b5bs_01_evBoxOk 4 ⟨715, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_59 :
    b5bs_01_evBoxOk 4 ⟨717, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_60 :
    b5bs_01_evBoxOk 4 ⟨719, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_61 :
    b5bs_01_evBoxOk 4 ⟨721, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_62 :
    b5bs_01_evBoxOk 4 ⟨723, 725, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_63 :
    b5bs_01_evBoxOk 4 ⟨725, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_64 :
    b5bs_01_evBoxOk 4 ⟨727, 729, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_65 :
    b5bs_01_evBoxOk 4 ⟨729, 731, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_66 :
    b5bs_01_evBoxOk 4 ⟨731, 733, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_67 :
    b5bs_01_evBoxOk 4 ⟨733, 735, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_68 :
    b5bs_01_evBoxOk 4 ⟨735, 737, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_69 :
    b5bs_01_evBoxOk 4 ⟨737, 739, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_70 :
    b5bs_01_evBoxOk 4 ⟨739, 741, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_71 :
    b5bs_01_evBoxOk 4 ⟨741, 743, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_72 :
    b5bs_01_evBoxOk 4 ⟨743, 745, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_73 :
    b5bs_01_evBoxOk 4 ⟨745, 747, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_74 :
    b5bs_01_evBoxOk 4 ⟨747, 749, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_75 :
    b5bs_01_evBoxOk 4 ⟨749, 751, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_76 :
    b5bs_01_evBoxOk 4 ⟨751, 753, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_77 :
    b5bs_01_evBoxOk 4 ⟨753, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_78 :
    b5bs_01_evBoxOk 4 ⟨755, 757, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_79 :
    b5bs_01_evBoxOk 4 ⟨757, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_80 :
    b5bs_01_evBoxOk 4 ⟨759, 761, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_81 :
    b5bs_01_evBoxOk 4 ⟨761, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_82 :
    b5bs_01_evBoxOk 4 ⟨763, 765, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_83 :
    b5bs_01_evBoxOk 4 ⟨765, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_84 :
    b5bs_01_evBoxOk 4 ⟨767, 769, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_85 :
    b5bs_01_evBoxOk 4 ⟨769, 771, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_86 :
    b5bs_01_evBoxOk 4 ⟨771, 773, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_87 :
    b5bs_01_evBoxOk 4 ⟨773, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_88 :
    b5bs_01_evBoxOk 4 ⟨775, 779, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_89 :
    b5bs_01_evBoxOk 4 ⟨779, 783, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_90 :
    b5bs_01_evBoxOk 4 ⟨783, 787, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_91 :
    b5bs_01_evBoxOk 4 ⟨787, 791, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_92 :
    b5bs_01_evBoxOk 4 ⟨791, 795, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_93 :
    b5bs_01_evBoxOk 4 ⟨795, 799, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_94 :
    b5bs_01_evBoxOk 4 ⟨799, 803, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_95 :
    b5bs_01_evBoxOk 4 ⟨803, 807, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_96 :
    b5bs_01_evBoxOk 4 ⟨807, 811, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_97 :
    b5bs_01_evBoxOk 4 ⟨811, 815, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_98 :
    b5bs_01_evBoxOk 4 ⟨815, 819, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_99 :
    b5bs_01_evBoxOk 4 ⟨819, 823, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_100 :
    b5bs_01_evBoxOk 4 ⟨823, 827, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_101 :
    b5bs_01_evBoxOk 4 ⟨827, 831, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_102 :
    b5bs_01_evBoxOk 4 ⟨831, 835, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_103 :
    b5bs_01_evBoxOk 4 ⟨835, 839, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_104 :
    b5bs_01_evBoxOk 4 ⟨839, 843, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_105 :
    b5bs_01_evBoxOk 4 ⟨843, 847, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_106 :
    b5bs_01_evBoxOk 4 ⟨847, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_107 :
    b5bs_01_evBoxOk 4 ⟨851, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_108 :
    b5bs_01_evBoxOk 4 ⟨855, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_109 :
    b5bs_01_evBoxOk 4 ⟨859, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_110 :
    b5bs_01_evBoxOk 4 ⟨863, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_111 :
    b5bs_01_evBoxOk 4 ⟨867, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_112 :
    b5bs_01_evBoxOk 4 ⟨871, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_113 :
    b5bs_01_evBoxOk 4 ⟨875, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_114 :
    b5bs_01_evBoxOk 4 ⟨879, 883, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_115 :
    b5bs_01_evBoxOk 4 ⟨883, 885, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_116 :
    b5bs_01_evBoxOk 4 ⟨885, 887, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_117 :
    b5bs_01_evBoxOk 4 ⟨887, 889, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_118 :
    b5bs_01_evBoxOk 4 ⟨889, 891, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_119 :
    b5bs_01_evBoxOk 4 ⟨891, 893, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_120 :
    b5bs_01_evBoxOk 4 ⟨893, 895, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_121 :
    b5bs_01_evBoxOk 4 ⟨895, 897, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_122 :
    b5bs_01_evBoxOk 4 ⟨897, 899, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_123 :
    b5bs_01_evBoxOk 4 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_124 :
    b5bs_01_evBoxOk 4 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_125 :
    b5bs_01_evBoxOk 4 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_126 :
    b5bs_01_evBoxOk 4 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_127 :
    b5bs_01_evBoxOk 4 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_128 :
    b5bs_01_evBoxOk 4 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_129 :
    b5bs_01_evBoxOk 4 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_130 :
    b5bs_01_evBoxOk 4 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_131 :
    b5bs_01_evBoxOk 4 ⟨915, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_132 :
    b5bs_01_evBoxOk 4 ⟨917, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_133 :
    b5bs_01_evBoxOk 4 ⟨919, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_134 :
    b5bs_01_evBoxOk 4 ⟨921, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_135 :
    b5bs_01_evBoxOk 4 ⟨923, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_136 :
    b5bs_01_evBoxOk 4 ⟨925, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_137 :
    b5bs_01_evBoxOk 4 ⟨927, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_138 :
    b5bs_01_evBoxOk 4 ⟨929, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_139 :
    b5bs_01_evBoxOk 4 ⟨931, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_140 :
    b5bs_01_evBoxOk 4 ⟨933, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_141 :
    b5bs_01_evBoxOk 4 ⟨935, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_142 :
    b5bs_01_evBoxOk 4 ⟨937, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_143 :
    b5bs_01_evBoxOk 4 ⟨939, 941, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_144 :
    b5bs_01_evBoxOk 4 ⟨941, 943, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_145 :
    b5bs_01_evBoxOk 4 ⟨943, 945, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_146 :
    b5bs_01_evBoxOk 4 ⟨945, 946, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_147 :
    b5bs_01_evBoxOk 4 ⟨946, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_148 :
    b5bs_01_evBoxOk 4 ⟨947, 948, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_149 :
    b5bs_01_evBoxOk 4 ⟨948, 949, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_150 :
    b5bs_01_evBoxOk 4 ⟨949, 950, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_151 :
    b5bs_01_evBoxOk 4 ⟨950, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_152 :
    b5bs_01_evBoxOk 4 ⟨951, 952, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_153 :
    b5bs_01_evBoxOk 4 ⟨952, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_154 :
    b5bs_01_evBoxOk 4 ⟨953, 954, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_155 :
    b5bs_01_evBoxOk 4 ⟨954, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_156 :
    b5bs_01_evBoxOk 4 ⟨955, 956, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_157 :
    b5bs_01_evBoxOk 4 ⟨956, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_158 :
    b5bs_01_evBoxOk 4 ⟨957, 958, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_159 :
    b5bs_01_evBoxOk 4 ⟨958, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_160 :
    b5bs_01_evBoxOk 4 ⟨959, 960, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_161 :
    b5bs_01_evBoxOk 4 ⟨960, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_162 :
    b5bs_01_evBoxOk 4 ⟨961, 962, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_163 :
    b5bs_01_evBoxOk 4 ⟨962, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_164 :
    b5bs_01_evBoxOk 4 ⟨963, 964, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_165 :
    b5bs_01_evBoxOk 4 ⟨964, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_166 :
    b5bs_01_evBoxOk 4 ⟨965, 966, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_167 :
    b5bs_01_evBoxOk 4 ⟨966, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_168 :
    b5bs_01_evBoxOk 4 ⟨967, 968, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_169 :
    b5bs_01_evBoxOk 4 ⟨968, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_170 :
    b5bs_01_evBoxOk 4 ⟨969, 970, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_171 :
    b5bs_01_evBoxOk 4 ⟨970, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_172 :
    b5bs_01_evBoxOk 4 ⟨971, 972, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_173 :
    b5bs_01_evBoxOk 4 ⟨972, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_174 :
    b5bs_01_evBoxOk 4 ⟨973, 974, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_175 :
    b5bs_01_evBoxOk 4 ⟨974, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_176 :
    b5bs_01_evBoxOk 4 ⟨975, 976, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_177 :
    b5bs_01_evBoxOk 4 ⟨976, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_178 :
    b5bs_01_evBoxOk 4 ⟨977, 978, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_179 :
    b5bs_01_evBoxOk 4 ⟨978, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_180 :
    b5bs_01_evBoxOk 4 ⟨979, 980, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_181 :
    b5bs_01_evBoxOk 4 ⟨980, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_182 :
    b5bs_01_evBoxOk 4 ⟨981, 982, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_183 :
    b5bs_01_evBoxOk 4 ⟨982, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_184 :
    b5bs_01_evBoxOk 4 ⟨983, 984, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_185 :
    b5bs_01_evBoxOk 4 ⟨984, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_186 :
    b5bs_01_evBoxOk 4 ⟨985, 986, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_187 :
    b5bs_01_evBoxOk 4 ⟨986, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_188 :
    b5bs_01_evBoxOk 4 ⟨987, 988, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_189 :
    b5bs_01_evBoxOk 4 ⟨988, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_190 :
    b5bs_01_evBoxOk 4 ⟨989, 990, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_191 :
    b5bs_01_evBoxOk 4 ⟨990, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_192 :
    b5bs_01_evBoxOk 4 ⟨991, 993, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_193 :
    b5bs_01_evBoxOk 4 ⟨993, 995, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_194 :
    b5bs_01_evBoxOk 4 ⟨995, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_195 :
    b5bs_01_evBoxOk 4 ⟨997, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_196 :
    b5bs_01_evBoxOk 4 ⟨999, 1001, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_197 :
    b5bs_01_evBoxOk 4 ⟨1001, 1003, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_198 :
    b5bs_01_evBoxOk 4 ⟨1003, 1005, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_199 :
    b5bs_01_evBoxOk 4 ⟨1005, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_200 :
    b5bs_01_evBoxOk 4 ⟨1007, 1009, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_201 :
    b5bs_01_evBoxOk 4 ⟨1009, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_202 :
    b5bs_01_evBoxOk 4 ⟨1011, 1013, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_203 :
    b5bs_01_evBoxOk 4 ⟨1013, 1015, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_204 :
    b5bs_01_evBoxOk 4 ⟨1015, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_205 :
    b5bs_01_evBoxOk 4 ⟨1017, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_206 :
    b5bs_01_evBoxOk 4 ⟨1019, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_207 :
    b5bs_01_evBoxOk 4 ⟨1021, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_208 :
    b5bs_01_evBoxOk 4 ⟨1023, 1025, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_209 :
    b5bs_01_evBoxOk 4 ⟨1025, 1027, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_210 :
    b5bs_01_evBoxOk 4 ⟨1027, 1029, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_211 :
    b5bs_01_evBoxOk 4 ⟨1029, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_212 :
    b5bs_01_evBoxOk 4 ⟨1031, 1033, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_213 :
    b5bs_01_evBoxOk 4 ⟨1033, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_214 :
    b5bs_01_evBoxOk 4 ⟨1035, 1037, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_215 :
    b5bs_01_evBoxOk 4 ⟨1037, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_216 :
    b5bs_01_evBoxOk 4 ⟨1039, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_217 :
    b5bs_01_evBoxOk 4 ⟨1041, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_218 :
    b5bs_01_evBoxOk 4 ⟨1043, 1045, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_219 :
    b5bs_01_evBoxOk 4 ⟨1045, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_220 :
    b5bs_01_evBoxOk 4 ⟨1047, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_221 :
    b5bs_01_evBoxOk 4 ⟨1049, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_222 :
    b5bs_01_evBoxOk 4 ⟨1051, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_223 :
    b5bs_01_evBoxOk 4 ⟨1053, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_224 :
    b5bs_01_evBoxOk 4 ⟨1055, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_225 :
    b5bs_01_evBoxOk 4 ⟨1057, 1061, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_226 :
    b5bs_01_evBoxOk 4 ⟨1061, 1065, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_227 :
    b5bs_01_evBoxOk 4 ⟨1065, 1069, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_228 :
    b5bs_01_evBoxOk 4 ⟨1069, 1073, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_229 :
    b5bs_01_evBoxOk 4 ⟨1073, 1077, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_230 :
    b5bs_01_evBoxOk 4 ⟨1077, 1081, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_231 :
    b5bs_01_evBoxOk 4 ⟨1081, 1085, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_232 :
    b5bs_01_evBoxOk 4 ⟨1085, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_233 :
    b5bs_01_evBoxOk 4 ⟨1089, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_234 :
    b5bs_01_evBoxOk 4 ⟨1093, 1097, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_235 :
    b5bs_01_evBoxOk 4 ⟨1097, 1101, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_236 :
    b5bs_01_evBoxOk 4 ⟨1101, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_237 :
    b5bs_01_evBoxOk 4 ⟨1105, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_238 :
    b5bs_01_evBoxOk 4 ⟨1109, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_239 :
    b5bs_01_evBoxOk 4 ⟨1113, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_240 :
    b5bs_01_evBoxOk 4 ⟨1117, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_241 :
    b5bs_01_evBoxOk 4 ⟨1121, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_242 :
    b5bs_01_evBoxOk 4 ⟨1125, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_243 :
    b5bs_01_evBoxOk 4 ⟨1129, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_244 :
    b5bs_01_evBoxOk 4 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_245 :
    b5bs_01_evBoxOk 4 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_246 :
    b5bs_01_evBoxOk 4 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_247 :
    b5bs_01_evBoxOk 4 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_248 :
    b5bs_01_evBoxOk 4 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_249 :
    b5bs_01_evBoxOk 4 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_250 :
    b5bs_01_evBoxOk 4 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_251 :
    b5bs_01_evBoxOk 4 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_252 :
    b5bs_01_evBoxOk 4 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_253 :
    b5bs_01_evBoxOk 4 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_254 :
    b5bs_01_evBoxOk 4 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_255 :
    b5bs_01_evBoxOk 4 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_256 :
    b5bs_01_evBoxOk 4 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_257 :
    b5bs_01_evBoxOk 4 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_258 :
    b5bs_01_evBoxOk 4 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_259 :
    b5bs_01_evBoxOk 4 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_260 :
    b5bs_01_evBoxOk 4 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_261 :
    b5bs_01_evBoxOk 4 ⟨1201, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_262 :
    b5bs_01_evBoxOk 4 ⟨1205, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_263 :
    b5bs_01_evBoxOk 4 ⟨1209, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_264 :
    b5bs_01_evBoxOk 4 ⟨1213, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_265 :
    b5bs_01_evBoxOk 4 ⟨1217, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_266 :
    b5bs_01_evBoxOk 4 ⟨1221, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_267 :
    b5bs_01_evBoxOk 4 ⟨1225, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_268 :
    b5bs_01_evBoxOk 4 ⟨1229, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_269 :
    b5bs_01_evBoxOk 4 ⟨1233, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_270 :
    b5bs_01_evBoxOk 4 ⟨1237, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_271 :
    b5bs_01_evBoxOk 4 ⟨1241, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_272 :
    b5bs_01_evBoxOk 4 ⟨1245, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_273 :
    b5bs_01_evBoxOk 4 ⟨1249, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_274 :
    b5bs_01_evBoxOk 4 ⟨1253, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_275 :
    b5bs_01_evBoxOk 4 ⟨1257, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_276 :
    b5bs_01_evBoxOk 4 ⟨1261, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_277 :
    b5bs_01_evBoxOk 4 ⟨1265, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_278 :
    b5bs_01_evBoxOk 4 ⟨1269, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_279 :
    b5bs_01_evBoxOk 4 ⟨1273, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_280 :
    b5bs_01_evBoxOk 4 ⟨1277, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_281 :
    b5bs_01_evBoxOk 4 ⟨1281, 1285, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_282 :
    b5bs_01_evBoxOk 4 ⟨1285, 1289, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_283 :
    b5bs_01_evBoxOk 4 ⟨1289, 1293, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_284 :
    b5bs_01_evBoxOk 4 ⟨1293, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_285 :
    b5bs_01_evBoxOk 4 ⟨1297, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_286 :
    b5bs_01_evBoxOk 4 ⟨1301, 1305, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_287 :
    b5bs_01_evBoxOk 4 ⟨1305, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_288 :
    b5bs_01_evBoxOk 4 ⟨1309, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_289 :
    b5bs_01_evBoxOk 4 ⟨1313, 1317, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_290 :
    b5bs_01_evBoxOk 4 ⟨1317, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_291 :
    b5bs_01_evBoxOk 4 ⟨1319, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_292 :
    b5bs_01_evBoxOk 4 ⟨1321, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_293 :
    b5bs_01_evBoxOk 4 ⟨1323, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_294 :
    b5bs_01_evBoxOk 4 ⟨1325, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_295 :
    b5bs_01_evBoxOk 4 ⟨1327, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_296 :
    b5bs_01_evBoxOk 4 ⟨1329, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_297 :
    b5bs_01_evBoxOk 4 ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_298 :
    b5bs_01_evBoxOk 4 ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_299 :
    b5bs_01_evBoxOk 4 ⟨1335, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_300 :
    b5bs_01_evBoxOk 4 ⟨1337, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_301 :
    b5bs_01_evBoxOk 4 ⟨1339, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_302 :
    b5bs_01_evBoxOk 4 ⟨1341, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_303 :
    b5bs_01_evBoxOk 4 ⟨1343, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_304 :
    b5bs_01_evBoxOk 4 ⟨1345, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_305 :
    b5bs_01_evBoxOk 4 ⟨1347, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_306 :
    b5bs_01_evBoxOk 4 ⟨1349, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_307 :
    b5bs_01_evBoxOk 4 ⟨1351, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_308 :
    b5bs_01_evBoxOk 4 ⟨1353, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_309 :
    b5bs_01_evBoxOk 4 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_310 :
    b5bs_01_evBoxOk 4 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_311 :
    b5bs_01_evBoxOk 4 ⟨1359, 1363, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_312 :
    b5bs_01_evBoxOk 4 ⟨1363, 1367, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_313 :
    b5bs_01_evBoxOk 4 ⟨1367, 1371, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_314 :
    b5bs_01_evBoxOk 4 ⟨1371, 1375, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_315 :
    b5bs_01_evBoxOk 4 ⟨1375, 1379, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_316 :
    b5bs_01_evBoxOk 4 ⟨1379, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_317 :
    b5bs_01_evBoxOk 4 ⟨1383, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_318 :
    b5bs_01_evBoxOk 4 ⟨1387, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_319 :
    b5bs_01_evBoxOk 4 ⟨1391, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_320 :
    b5bs_01_evBoxOk 4 ⟨1395, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_321 :
    b5bs_01_evBoxOk 4 ⟨1399, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_322 :
    b5bs_01_evBoxOk 4 ⟨1403, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_323 :
    b5bs_01_evBoxOk 4 ⟨1407, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_324 :
    b5bs_01_evBoxOk 4 ⟨1411, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_325 :
    b5bs_01_evBoxOk 4 ⟨1415, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_326 :
    b5bs_01_evBoxOk 4 ⟨1419, 1423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_327 :
    b5bs_01_evBoxOk 4 ⟨1423, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_328 :
    b5bs_01_evBoxOk 4 ⟨1427, 1431, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_329 :
    b5bs_01_evBoxOk 4 ⟨1431, 1435, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_330 :
    b5bs_01_evBoxOk 4 ⟨1435, 1439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_331 :
    b5bs_01_evBoxOk 4 ⟨1439, 1443, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_332 :
    b5bs_01_evBoxOk 4 ⟨1443, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_333 :
    b5bs_01_evBoxOk 4 ⟨1447, 1451, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_334 :
    b5bs_01_evBoxOk 4 ⟨1451, 1455, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_335 :
    b5bs_01_evBoxOk 4 ⟨1455, 1463, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_336 :
    b5bs_01_evBoxOk 4 ⟨1463, 1471, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_337 :
    b5bs_01_evBoxOk 4 ⟨1471, 1479, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_338 :
    b5bs_01_evBoxOk 4 ⟨1479, 1487, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_339 :
    b5bs_01_evBoxOk 4 ⟨1487, 1495, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_340 :
    b5bs_01_evBoxOk 4 ⟨1495, 1503, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_341 :
    b5bs_01_evBoxOk 4 ⟨1503, 1511, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_342 :
    b5bs_01_evBoxOk 4 ⟨1511, 1519, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_343 :
    b5bs_01_evBoxOk 4 ⟨1519, 1527, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_344 :
    b5bs_01_evBoxOk 4 ⟨1527, 1535, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_345 :
    b5bs_01_evBoxOk 4 ⟨1535, 1543, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_346 :
    b5bs_01_evBoxOk 4 ⟨1543, 1551, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_347 :
    b5bs_01_evBoxOk 4 ⟨1551, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_348 :
    b5bs_01_evBoxOk 4 ⟨1559, 1567, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_349 :
    b5bs_01_evBoxOk 4 ⟨1567, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_350 :
    b5bs_01_evBoxOk 4 ⟨1575, 1583, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_351 :
    b5bs_01_evBoxOk 4 ⟨1583, 1591, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_352 :
    b5bs_01_evBoxOk 4 ⟨1591, 1599, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_353 :
    b5bs_01_evBoxOk 4 ⟨1599, 1607, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_354 :
    b5bs_01_evBoxOk 4 ⟨1607, 1623, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_355 :
    b5bs_01_evBoxOk 4 ⟨1623, 1639, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_356 :
    b5bs_01_evBoxOk 4 ⟨1639, 1655, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_357 :
    b5bs_01_evBoxOk 4 ⟨1655, 1671, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_358 :
    b5bs_01_evBoxOk 4 ⟨1671, 1687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_359 :
    b5bs_01_evBoxOk 4 ⟨1687, 1703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_360 :
    b5bs_01_evBoxOk 4 ⟨1703, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_361 :
    b5bs_01_evBoxOk 4 ⟨1719, 1735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_362 :
    b5bs_01_evBoxOk 4 ⟨1735, 1751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_363 :
    b5bs_01_evBoxOk 4 ⟨1751, 1767, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_364 :
    b5bs_01_evBoxOk 4 ⟨1767, 1783, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_365 :
    b5bs_01_evBoxOk 4 ⟨1783, 1799, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_366 :
    b5bs_01_evBoxOk 4 ⟨1799, 1815, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_367 :
    b5bs_01_evBoxOk 4 ⟨1815, 1831, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_368 :
    b5bs_01_evBoxOk 4 ⟨1831, 1847, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_369 :
    b5bs_01_evBoxOk 4 ⟨1847, 1863, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_370 :
    b5bs_01_evBoxOk 4 ⟨1863, 1879, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_371 :
    b5bs_01_evBoxOk 4 ⟨1879, 1895, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_372 :
    b5bs_01_evBoxOk 4 ⟨1895, 1911, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_373 :
    b5bs_01_evBoxOk 4 ⟨1911, 1943, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_374 :
    b5bs_01_evBoxOk 4 ⟨1943, 1975, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_375 :
    b5bs_01_evBoxOk 4 ⟨1975, 2007, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_376 :
    b5bs_01_evBoxOk 4 ⟨2007, 2039, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_377 :
    b5bs_01_evBoxOk 4 ⟨2039, 2071, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_378 :
    b5bs_01_evBoxOk 4 ⟨2071, 2103, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_379 :
    b5bs_01_evBoxOk 4 ⟨2103, 2135, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_380 :
    b5bs_01_evBoxOk 4 ⟨2135, 2167, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_381 :
    b5bs_01_evBoxOk 4 ⟨2167, 2199, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_382 :
    b5bs_01_evBoxOk 4 ⟨2199, 2231, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_383 :
    b5bs_01_evBoxOk 4 ⟨2231, 2263, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_384 :
    b5bs_01_evBoxOk 4 ⟨2263, 2295, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_385 :
    b5bs_01_evBoxOk 4 ⟨2295, 2327, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_386 :
    b5bs_01_evBoxOk 4 ⟨2327, 2359, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_387 :
    b5bs_01_evBoxOk 4 ⟨2359, 2391, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_388 :
    b5bs_01_evBoxOk 4 ⟨2391, 2423, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_389 :
    b5bs_01_evBoxOk 4 ⟨2423, 2455, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_390 :
    b5bs_01_evBoxOk 4 ⟨2455, 2487, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_391 :
    b5bs_01_evBoxOk 4 ⟨2487, 2519, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_392 :
    b5bs_01_evBoxOk 4 ⟨2519, 2583, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_393 :
    b5bs_01_evBoxOk 4 ⟨2583, 2647, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_394 :
    b5bs_01_evBoxOk 4 ⟨2647, 2711, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_395 :
    b5bs_01_evBoxOk 4 ⟨2711, 2775, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_396 :
    b5bs_01_evBoxOk 4 ⟨2775, 2839, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_397 :
    b5bs_01_evBoxOk 4 ⟨2839, 2903, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_398 :
    b5bs_01_evBoxOk 4 ⟨2903, 2967, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_399 :
    b5bs_01_evBoxOk 4 ⟨2967, 3031, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_400 :
    b5bs_01_evBoxOk 4 ⟨3031, 3095, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_401 :
    b5bs_01_evBoxOk 4 ⟨3095, 3159, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_402 :
    b5bs_01_evBoxOk 4 ⟨3159, 3223, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_403 :
    b5bs_01_evBoxOk 4 ⟨3223, 3287, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_404 :
    b5bs_01_evBoxOk 4 ⟨3287, 3351, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_405 :
    b5bs_01_evBoxOk 4 ⟨3351, 3415, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_406 :
    b5bs_01_evBoxOk 4 ⟨3415, 3479, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_407 :
    b5bs_01_evBoxOk 4 ⟨3479, 3543, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_408 :
    b5bs_01_evBoxOk 4 ⟨3543, 3607, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_409 :
    b5bs_01_evBoxOk 4 ⟨3607, 3671, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_410 :
    b5bs_01_evBoxOk 4 ⟨3671, 3735, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_411 :
    b5bs_01_evBoxOk 4 ⟨3735, 3863, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_412 :
    b5bs_01_evBoxOk 4 ⟨3863, 3991, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_413 :
    b5bs_01_evBoxOk 4 ⟨3991, 4119, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_414 :
    b5bs_01_evBoxOk 4 ⟨4119, 4247, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_415 :
    b5bs_01_evBoxOk 4 ⟨4247, 4375, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_416 :
    b5bs_01_evBoxOk 4 ⟨4375, 4503, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_417 :
    b5bs_01_evBoxOk 4 ⟨4503, 4631, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_418 :
    b5bs_01_evBoxOk 4 ⟨4631, 4759, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_419 :
    b5bs_01_evBoxOk 4 ⟨4759, 4887, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_420 :
    b5bs_01_evBoxOk 4 ⟨4887, 5015, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_421 :
    b5bs_01_evBoxOk 4 ⟨5015, 5143, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_422 :
    b5bs_01_evBoxOk 4 ⟨5143, 5271, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_423 :
    b5bs_01_evBoxOk 4 ⟨5271, 5399, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_424 :
    b5bs_01_evBoxOk 4 ⟨5399, 5527, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_425 :
    b5bs_01_evBoxOk 4 ⟨5527, 5655, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_426 :
    b5bs_01_evBoxOk 4 ⟨5655, 5783, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_427 :
    b5bs_01_evBoxOk 4 ⟨5783, 5911, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_428 :
    b5bs_01_evBoxOk 4 ⟨5911, 6144, 128, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bs_01_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      719 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      5 1 (b5bs_01_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_59 <|
  hr
private theorem b5bs_01_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      893 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      719 128 (b5bs_01_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_119 <|
  hr
private theorem b5bs_01_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      979 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      893 128 (b5bs_01_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_179 <|
  hr
private theorem b5bs_01_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      1117 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      979 128 (b5bs_01_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_239 <|
  hr
private theorem b5bs_01_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      1337 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      1117 128 (b5bs_01_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_299 <|
  hr
private theorem b5bs_01_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      1703 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      1337 128 (b5bs_01_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_359 <|
  hr
private theorem b5bs_01_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      4887 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      1703 128 (b5bs_01_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_419 <|
  hr
private theorem b5bs_01_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      4887 128 b5bs_01_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_01_ev4_428 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5bs_01_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_m11 b5bs_01_m12 b5bs_01_m22
      b5bs_01_m11Col b5bs_01_m12Col b5bs_01_m22Col
      b5bs_01_hsI b5bs_01_hσI b5bs_01_heI
      4 48 1
      5 1 b5bs_01_ev4_boxes = true :=
  b5bs_01_ev4_ok_s0 <|
  b5bs_01_ev4_ok_s1 <|
  b5bs_01_ev4_ok_s2 <|
  b5bs_01_ev4_ok_s3 <|
  b5bs_01_ev4_ok_s4 <|
  b5bs_01_ev4_ok_s5 <|
  b5bs_01_ev4_ok_s6 <|
  b5bs_01_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
