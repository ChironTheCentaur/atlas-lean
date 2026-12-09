/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bCore

/-!
# Single Spin Chunk 1 for `[0.51735, 0.51770] x [1.4250, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `top_0b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0b_sp4_0 :
    top_0b_boxOk 4 ⟨1280, 1281, 256, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_1 :
    top_0b_boxOk 4 ⟨1281, 1282, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_2 :
    top_0b_boxOk 4 ⟨1282, 1283, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_3 :
    top_0b_boxOk 4 ⟨1283, 1284, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_4 :
    top_0b_boxOk 4 ⟨1284, 1285, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_5 :
    top_0b_boxOk 4 ⟨1285, 1286, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_6 :
    top_0b_boxOk 4 ⟨643, 644, 128, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_7 :
    top_0b_boxOk 4 ⟨644, 645, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_8 :
    top_0b_boxOk 4 ⟨645, 646, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_9 :
    top_0b_boxOk 4 ⟨646, 647, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_10 :
    top_0b_boxOk 4 ⟨647, 648, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_11 :
    top_0b_boxOk 4 ⟨648, 649, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_12 :
    top_0b_boxOk 4 ⟨649, 650, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_13 :
    top_0b_boxOk 4 ⟨650, 651, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_14 :
    top_0b_boxOk 4 ⟨651, 652, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_15 :
    top_0b_boxOk 4 ⟨652, 653, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_16 :
    top_0b_boxOk 4 ⟨653, 654, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_17 :
    top_0b_boxOk 4 ⟨654, 655, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_18 :
    top_0b_boxOk 4 ⟨655, 656, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_19 :
    top_0b_boxOk 4 ⟨656, 657, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_20 :
    top_0b_boxOk 4 ⟨657, 658, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_21 :
    top_0b_boxOk 4 ⟨658, 659, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_22 :
    top_0b_boxOk 4 ⟨659, 660, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_23 :
    top_0b_boxOk 4 ⟨660, 661, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_24 :
    top_0b_boxOk 4 ⟨661, 662, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_25 :
    top_0b_boxOk 4 ⟨662, 663, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_26 :
    top_0b_boxOk 4 ⟨663, 664, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_27 :
    top_0b_boxOk 4 ⟨664, 665, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_28 :
    top_0b_boxOk 4 ⟨665, 666, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_29 :
    top_0b_boxOk 4 ⟨666, 667, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_30 :
    top_0b_boxOk 4 ⟨667, 668, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_31 :
    top_0b_boxOk 4 ⟨668, 669, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_32 :
    top_0b_boxOk 4 ⟨669, 670, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_33 :
    top_0b_boxOk 4 ⟨670, 671, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_34 :
    top_0b_boxOk 4 ⟨671, 672, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_35 :
    top_0b_boxOk 4 ⟨672, 673, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_36 :
    top_0b_boxOk 4 ⟨673, 674, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_37 :
    top_0b_boxOk 4 ⟨674, 675, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_38 :
    top_0b_boxOk 4 ⟨675, 676, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_39 :
    top_0b_boxOk 4 ⟨676, 677, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_40 :
    top_0b_boxOk 4 ⟨677, 678, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_41 :
    top_0b_boxOk 4 ⟨678, 679, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_42 :
    top_0b_boxOk 4 ⟨679, 680, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_43 :
    top_0b_boxOk 4 ⟨680, 681, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_44 :
    top_0b_boxOk 4 ⟨681, 682, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_45 :
    top_0b_boxOk 4 ⟨682, 683, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_46 :
    top_0b_boxOk 4 ⟨683, 684, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_47 :
    top_0b_boxOk 4 ⟨684, 685, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_48 :
    top_0b_boxOk 4 ⟨685, 686, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_49 :
    top_0b_boxOk 4 ⟨686, 687, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_50 :
    top_0b_boxOk 4 ⟨687, 688, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_51 :
    top_0b_boxOk 4 ⟨688, 689, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_52 :
    top_0b_boxOk 4 ⟨689, 690, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_53 :
    top_0b_boxOk 4 ⟨690, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_54 :
    top_0b_boxOk 4 ⟨691, 692, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_55 :
    top_0b_boxOk 4 ⟨692, 693, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_56 :
    top_0b_boxOk 4 ⟨693, 694, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_57 :
    top_0b_boxOk 4 ⟨694, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_58 :
    top_0b_boxOk 4 ⟨695, 697, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_59 :
    top_0b_boxOk 4 ⟨697, 699, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_60 :
    top_0b_boxOk 4 ⟨699, 701, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_61 :
    top_0b_boxOk 4 ⟨701, 703, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_62 :
    top_0b_boxOk 4 ⟨703, 705, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_63 :
    top_0b_boxOk 4 ⟨705, 707, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_64 :
    top_0b_boxOk 4 ⟨707, 709, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_65 :
    top_0b_boxOk 4 ⟨709, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_66 :
    top_0b_boxOk 4 ⟨711, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_67 :
    top_0b_boxOk 4 ⟨713, 715, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_68 :
    top_0b_boxOk 4 ⟨715, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_69 :
    top_0b_boxOk 4 ⟨717, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_70 :
    top_0b_boxOk 4 ⟨719, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_71 :
    top_0b_boxOk 4 ⟨721, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_72 :
    top_0b_boxOk 4 ⟨723, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_73 :
    top_0b_boxOk 4 ⟨725, 727, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_74 :
    top_0b_boxOk 4 ⟨727, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_75 :
    top_0b_boxOk 4 ⟨729, 731, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_76 :
    top_0b_boxOk 4 ⟨731, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_77 :
    top_0b_boxOk 4 ⟨733, 735, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_78 :
    top_0b_boxOk 4 ⟨735, 737, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_79 :
    top_0b_boxOk 4 ⟨737, 739, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_80 :
    top_0b_boxOk 4 ⟨739, 741, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_81 :
    top_0b_boxOk 4 ⟨741, 743, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_82 :
    top_0b_boxOk 4 ⟨743, 745, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_83 :
    top_0b_boxOk 4 ⟨745, 747, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_84 :
    top_0b_boxOk 4 ⟨747, 751, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_85 :
    top_0b_boxOk 4 ⟨751, 755, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_86 :
    top_0b_boxOk 4 ⟨755, 759, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_87 :
    top_0b_boxOk 4 ⟨759, 763, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_88 :
    top_0b_boxOk 4 ⟨763, 767, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_89 :
    top_0b_boxOk 4 ⟨767, 771, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_90 :
    top_0b_boxOk 4 ⟨771, 775, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_91 :
    top_0b_boxOk 4 ⟨775, 779, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_92 :
    top_0b_boxOk 4 ⟨779, 783, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_93 :
    top_0b_boxOk 4 ⟨783, 787, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_94 :
    top_0b_boxOk 4 ⟨787, 791, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_95 :
    top_0b_boxOk 4 ⟨791, 795, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_96 :
    top_0b_boxOk 4 ⟨795, 799, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_97 :
    top_0b_boxOk 4 ⟨799, 803, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_98 :
    top_0b_boxOk 4 ⟨803, 807, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_99 :
    top_0b_boxOk 4 ⟨807, 811, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_100 :
    top_0b_boxOk 4 ⟨811, 815, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_101 :
    top_0b_boxOk 4 ⟨815, 819, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_102 :
    top_0b_boxOk 4 ⟨819, 823, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_103 :
    top_0b_boxOk 4 ⟨823, 827, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_104 :
    top_0b_boxOk 4 ⟨827, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_105 :
    top_0b_boxOk 4 ⟨831, 835, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_106 :
    top_0b_boxOk 4 ⟨835, 839, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_107 :
    top_0b_boxOk 4 ⟨839, 843, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_108 :
    top_0b_boxOk 4 ⟨843, 847, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_109 :
    top_0b_boxOk 4 ⟨847, 851, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_110 :
    top_0b_boxOk 4 ⟨851, 855, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_111 :
    top_0b_boxOk 4 ⟨855, 859, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_112 :
    top_0b_boxOk 4 ⟨859, 863, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_113 :
    top_0b_boxOk 4 ⟨863, 867, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_114 :
    top_0b_boxOk 4 ⟨867, 871, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_115 :
    top_0b_boxOk 4 ⟨871, 875, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_116 :
    top_0b_boxOk 4 ⟨875, 879, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_117 :
    top_0b_boxOk 4 ⟨879, 883, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_118 :
    top_0b_boxOk 4 ⟨883, 887, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_119 :
    top_0b_boxOk 4 ⟨887, 891, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_120 :
    top_0b_boxOk 4 ⟨891, 895, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_121 :
    top_0b_boxOk 4 ⟨895, 899, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_122 :
    top_0b_boxOk 4 ⟨899, 903, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_123 :
    top_0b_boxOk 4 ⟨903, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_124 :
    top_0b_boxOk 4 ⟨907, 911, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_125 :
    top_0b_boxOk 4 ⟨911, 915, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_126 :
    top_0b_boxOk 4 ⟨915, 919, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_127 :
    top_0b_boxOk 4 ⟨919, 921, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_128 :
    top_0b_boxOk 4 ⟨921, 923, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_129 :
    top_0b_boxOk 4 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_130 :
    top_0b_boxOk 4 ⟨925, 927, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_131 :
    top_0b_boxOk 4 ⟨927, 929, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_132 :
    top_0b_boxOk 4 ⟨929, 931, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_133 :
    top_0b_boxOk 4 ⟨931, 933, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_134 :
    top_0b_boxOk 4 ⟨933, 935, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_135 :
    top_0b_boxOk 4 ⟨935, 937, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_136 :
    top_0b_boxOk 4 ⟨937, 939, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_137 :
    top_0b_boxOk 4 ⟨939, 941, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_138 :
    top_0b_boxOk 4 ⟨941, 943, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_139 :
    top_0b_boxOk 4 ⟨943, 945, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_140 :
    top_0b_boxOk 4 ⟨945, 947, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_141 :
    top_0b_boxOk 4 ⟨947, 949, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_142 :
    top_0b_boxOk 4 ⟨949, 951, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_143 :
    top_0b_boxOk 4 ⟨951, 953, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_144 :
    top_0b_boxOk 4 ⟨953, 955, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_145 :
    top_0b_boxOk 4 ⟨955, 957, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_146 :
    top_0b_boxOk 4 ⟨957, 959, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_147 :
    top_0b_boxOk 4 ⟨959, 961, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_148 :
    top_0b_boxOk 4 ⟨961, 963, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_149 :
    top_0b_boxOk 4 ⟨963, 965, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_150 :
    top_0b_boxOk 4 ⟨965, 967, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_151 :
    top_0b_boxOk 4 ⟨967, 969, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_152 :
    top_0b_boxOk 4 ⟨969, 971, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_153 :
    top_0b_boxOk 4 ⟨971, 973, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_154 :
    top_0b_boxOk 4 ⟨973, 975, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_155 :
    top_0b_boxOk 4 ⟨975, 977, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_156 :
    top_0b_boxOk 4 ⟨977, 979, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_157 :
    top_0b_boxOk 4 ⟨979, 981, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_158 :
    top_0b_boxOk 4 ⟨981, 983, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_159 :
    top_0b_boxOk 4 ⟨983, 985, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_160 :
    top_0b_boxOk 4 ⟨985, 987, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_161 :
    top_0b_boxOk 4 ⟨987, 989, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_162 :
    top_0b_boxOk 4 ⟨989, 991, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_163 :
    top_0b_boxOk 4 ⟨991, 993, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_164 :
    top_0b_boxOk 4 ⟨993, 995, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_165 :
    top_0b_boxOk 4 ⟨995, 997, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_166 :
    top_0b_boxOk 4 ⟨997, 999, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_167 :
    top_0b_boxOk 4 ⟨999, 1001, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_168 :
    top_0b_boxOk 4 ⟨1001, 1003, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_169 :
    top_0b_boxOk 4 ⟨1003, 1005, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_170 :
    top_0b_boxOk 4 ⟨1005, 1007, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_171 :
    top_0b_boxOk 4 ⟨1007, 1009, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_172 :
    top_0b_boxOk 4 ⟨1009, 1011, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_173 :
    top_0b_boxOk 4 ⟨1011, 1013, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_174 :
    top_0b_boxOk 4 ⟨1013, 1015, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_175 :
    top_0b_boxOk 4 ⟨1015, 1017, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_176 :
    top_0b_boxOk 4 ⟨1017, 1021, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_177 :
    top_0b_boxOk 4 ⟨1021, 1025, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_178 :
    top_0b_boxOk 4 ⟨1025, 1029, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_179 :
    top_0b_boxOk 4 ⟨1029, 1033, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_180 :
    top_0b_boxOk 4 ⟨1033, 1037, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_181 :
    top_0b_boxOk 4 ⟨1037, 1041, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_182 :
    top_0b_boxOk 4 ⟨1041, 1045, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_183 :
    top_0b_boxOk 4 ⟨1045, 1049, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_184 :
    top_0b_boxOk 4 ⟨1049, 1053, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_185 :
    top_0b_boxOk 4 ⟨1053, 1057, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_186 :
    top_0b_boxOk 4 ⟨1057, 1061, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_187 :
    top_0b_boxOk 4 ⟨1061, 1065, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_188 :
    top_0b_boxOk 4 ⟨1065, 1069, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_189 :
    top_0b_boxOk 4 ⟨1069, 1073, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_190 :
    top_0b_boxOk 4 ⟨1073, 1077, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_191 :
    top_0b_boxOk 4 ⟨1077, 1081, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_192 :
    top_0b_boxOk 4 ⟨1081, 1085, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_193 :
    top_0b_boxOk 4 ⟨1085, 1093, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_194 :
    top_0b_boxOk 4 ⟨1093, 1101, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_195 :
    top_0b_boxOk 4 ⟨1101, 1109, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_196 :
    top_0b_boxOk 4 ⟨1109, 1117, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_197 :
    top_0b_boxOk 4 ⟨1117, 1125, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_198 :
    top_0b_boxOk 4 ⟨1125, 1133, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_199 :
    top_0b_boxOk 4 ⟨1133, 1141, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_200 :
    top_0b_boxOk 4 ⟨1141, 1149, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_201 :
    top_0b_boxOk 4 ⟨1149, 1157, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_202 :
    top_0b_boxOk 4 ⟨1157, 1165, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_203 :
    top_0b_boxOk 4 ⟨1165, 1173, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_204 :
    top_0b_boxOk 4 ⟨1173, 1181, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_205 :
    top_0b_boxOk 4 ⟨1181, 1189, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_206 :
    top_0b_boxOk 4 ⟨1189, 1197, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_207 :
    top_0b_boxOk 4 ⟨1197, 1205, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_208 :
    top_0b_boxOk 4 ⟨1205, 1213, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_209 :
    top_0b_boxOk 4 ⟨1213, 1221, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_210 :
    top_0b_boxOk 4 ⟨1221, 1237, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_211 :
    top_0b_boxOk 4 ⟨1237, 1253, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_212 :
    top_0b_boxOk 4 ⟨1253, 1269, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_213 :
    top_0b_boxOk 4 ⟨1269, 1285, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_214 :
    top_0b_boxOk 4 ⟨1285, 1301, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_215 :
    top_0b_boxOk 4 ⟨1301, 1317, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_216 :
    top_0b_boxOk 4 ⟨1317, 1333, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_217 :
    top_0b_boxOk 4 ⟨1333, 1349, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_218 :
    top_0b_boxOk 4 ⟨1349, 1365, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_219 :
    top_0b_boxOk 4 ⟨1365, 1381, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_220 :
    top_0b_boxOk 4 ⟨1381, 1397, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_221 :
    top_0b_boxOk 4 ⟨1397, 1413, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_222 :
    top_0b_boxOk 4 ⟨1413, 1429, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_223 :
    top_0b_boxOk 4 ⟨1429, 1445, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_224 :
    top_0b_boxOk 4 ⟨1445, 1461, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_225 :
    top_0b_boxOk 4 ⟨1461, 1477, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_226 :
    top_0b_boxOk 4 ⟨1477, 1493, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_227 :
    top_0b_boxOk 4 ⟨1493, 1525, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_228 :
    top_0b_boxOk 4 ⟨1525, 1557, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_229 :
    top_0b_boxOk 4 ⟨1557, 1589, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_230 :
    top_0b_boxOk 4 ⟨1589, 1621, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_231 :
    top_0b_boxOk 4 ⟨1621, 1653, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_232 :
    top_0b_boxOk 4 ⟨1653, 1685, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_233 :
    top_0b_boxOk 4 ⟨1685, 1717, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_234 :
    top_0b_boxOk 4 ⟨1717, 1749, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_235 :
    top_0b_boxOk 4 ⟨1749, 1781, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_236 :
    top_0b_boxOk 4 ⟨1781, 1813, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_237 :
    top_0b_boxOk 4 ⟨1813, 1845, 128, 23, 5, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_238 :
    top_0b_boxOk 4 ⟨1845, 1877, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_239 :
    top_0b_boxOk 4 ⟨1877, 1909, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_240 :
    top_0b_boxOk 4 ⟨1909, 1941, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_241 :
    top_0b_boxOk 4 ⟨1941, 1973, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_242 :
    top_0b_boxOk 4 ⟨1973, 2037, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_243 :
    top_0b_boxOk 4 ⟨2037, 2101, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_244 :
    top_0b_boxOk 4 ⟨2101, 2165, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_245 :
    top_0b_boxOk 4 ⟨2165, 2229, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_246 :
    top_0b_boxOk 4 ⟨2229, 2293, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_247 :
    top_0b_boxOk 4 ⟨2293, 2357, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_248 :
    top_0b_boxOk 4 ⟨2357, 2421, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_249 :
    top_0b_boxOk 4 ⟨2421, 2485, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_250 :
    top_0b_boxOk 4 ⟨2485, 2549, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_251 :
    top_0b_boxOk 4 ⟨2549, 2613, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_252 :
    top_0b_boxOk 4 ⟨2613, 2677, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_253 :
    top_0b_boxOk 4 ⟨2677, 2741, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_254 :
    top_0b_boxOk 4 ⟨2741, 2805, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_255 :
    top_0b_boxOk 4 ⟨2805, 2869, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_256 :
    top_0b_boxOk 4 ⟨2869, 2997, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_257 :
    top_0b_boxOk 4 ⟨2997, 3125, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_258 :
    top_0b_boxOk 4 ⟨3125, 3253, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_259 :
    top_0b_boxOk 4 ⟨3253, 3381, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_260 :
    top_0b_boxOk 4 ⟨3381, 3509, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_261 :
    top_0b_boxOk 4 ⟨3509, 3637, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_262 :
    top_0b_boxOk 4 ⟨3637, 3765, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_263 :
    top_0b_boxOk 4 ⟨3765, 3893, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_264 :
    top_0b_boxOk 4 ⟨3893, 4021, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_265 :
    top_0b_boxOk 4 ⟨4021, 4149, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_266 :
    top_0b_boxOk 4 ⟨4149, 4277, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_267 :
    top_0b_boxOk 4 ⟨4277, 4405, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_268 :
    top_0b_boxOk 4 ⟨4405, 4533, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_269 :
    top_0b_boxOk 4 ⟨4533, 4789, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_270 :
    top_0b_boxOk 4 ⟨4789, 5045, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_271 :
    top_0b_boxOk 4 ⟨5045, 5301, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_272 :
    top_0b_boxOk 4 ⟨5301, 5557, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_273 :
    top_0b_boxOk 4 ⟨5557, 5813, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_274 :
    top_0b_boxOk 4 ⟨5813, 6069, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_275 :
    top_0b_boxOk 4 ⟨6069, 6325, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_276 :
    top_0b_boxOk 4 ⟨6325, 6581, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_277 :
    top_0b_boxOk 4 ⟨6581, 6837, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_278 :
    top_0b_boxOk 4 ⟨6837, 7093, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_279 :
    top_0b_boxOk 4 ⟨7093, 7349, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_280 :
    top_0b_boxOk 4 ⟨7349, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      4 60 1
      699 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      4 60 1
      5 1 (top_0b_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_59 <|
  hr
private theorem top_0b_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      4 60 1
      891 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      4 60 1
      699 128 (top_0b_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_119 <|
  hr
private theorem top_0b_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      4 60 1
      1033 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      4 60 1
      891 128 (top_0b_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_179 <|
  hr
private theorem top_0b_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      4 60 1
      1909 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      4 60 1
      1033 128 (top_0b_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_239 <|
  hr
private theorem top_0b_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      4 60 1
      1909 128 top_0b_sp4_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp4_280 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_0b_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      4 60 1
      5 1 top_0b_sp4_boxes = true :=
  top_0b_sp4_ok_s0 <|
  top_0b_sp4_ok_s1 <|
  top_0b_sp4_ok_s2 <|
  top_0b_sp4_ok_s3 <|
  top_0b_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
