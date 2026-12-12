/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS31Core

/-!
# Single Spin Chunk 0 for `[0.5075, 0.5085] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS31` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS31_sp2_0 :
    ltS31_boxOk 2 ⟨384, 385, 128, 35, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_1 :
    ltS31_boxOk 2 ⟨385, 387, 128, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_2 :
    ltS31_boxOk 2 ⟨387, 391, 128, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_3 :
    ltS31_boxOk 2 ⟨391, 395, 128, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_4 :
    ltS31_boxOk 2 ⟨395, 399, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_5 :
    ltS31_boxOk 2 ⟨399, 407, 128, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_6 :
    ltS31_boxOk 2 ⟨407, 415, 128, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_7 :
    ltS31_boxOk 2 ⟨415, 423, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_8 :
    ltS31_boxOk 2 ⟨423, 431, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_9 :
    ltS31_boxOk 2 ⟨431, 439, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_10 :
    ltS31_boxOk 2 ⟨439, 447, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_11 :
    ltS31_boxOk 2 ⟨447, 455, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_12 :
    ltS31_boxOk 2 ⟨455, 463, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_13 :
    ltS31_boxOk 2 ⟨463, 471, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_14 :
    ltS31_boxOk 2 ⟨471, 479, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_15 :
    ltS31_boxOk 2 ⟨479, 487, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_16 :
    ltS31_boxOk 2 ⟨487, 495, 128, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_17 :
    ltS31_boxOk 2 ⟨495, 503, 128, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_18 :
    ltS31_boxOk 2 ⟨503, 511, 128, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_19 :
    ltS31_boxOk 2 ⟨511, 519, 128, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_20 :
    ltS31_boxOk 2 ⟨519, 527, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_21 :
    ltS31_boxOk 2 ⟨527, 535, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_22 :
    ltS31_boxOk 2 ⟨535, 543, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_23 :
    ltS31_boxOk 2 ⟨543, 551, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_24 :
    ltS31_boxOk 2 ⟨551, 559, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_25 :
    ltS31_boxOk 2 ⟨559, 567, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_26 :
    ltS31_boxOk 2 ⟨567, 575, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_27 :
    ltS31_boxOk 2 ⟨575, 583, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_28 :
    ltS31_boxOk 2 ⟨583, 591, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_29 :
    ltS31_boxOk 2 ⟨591, 599, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_30 :
    ltS31_boxOk 2 ⟨599, 607, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_31 :
    ltS31_boxOk 2 ⟨607, 615, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_32 :
    ltS31_boxOk 2 ⟨615, 623, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_33 :
    ltS31_boxOk 2 ⟨623, 631, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_34 :
    ltS31_boxOk 2 ⟨631, 639, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_35 :
    ltS31_boxOk 2 ⟨639, 647, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_36 :
    ltS31_boxOk 2 ⟨647, 655, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_37 :
    ltS31_boxOk 2 ⟨655, 663, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_38 :
    ltS31_boxOk 2 ⟨663, 671, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_39 :
    ltS31_boxOk 2 ⟨671, 679, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_40 :
    ltS31_boxOk 2 ⟨679, 687, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_41 :
    ltS31_boxOk 2 ⟨687, 695, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_42 :
    ltS31_boxOk 2 ⟨695, 703, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_43 :
    ltS31_boxOk 2 ⟨703, 707, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_44 :
    ltS31_boxOk 2 ⟨707, 711, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_45 :
    ltS31_boxOk 2 ⟨711, 715, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_46 :
    ltS31_boxOk 2 ⟨715, 719, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_47 :
    ltS31_boxOk 2 ⟨719, 723, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_48 :
    ltS31_boxOk 2 ⟨723, 727, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_49 :
    ltS31_boxOk 2 ⟨727, 731, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_50 :
    ltS31_boxOk 2 ⟨731, 735, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_51 :
    ltS31_boxOk 2 ⟨735, 737, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_52 :
    ltS31_boxOk 2 ⟨737, 739, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_53 :
    ltS31_boxOk 2 ⟨739, 741, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_54 :
    ltS31_boxOk 2 ⟨741, 743, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_55 :
    ltS31_boxOk 2 ⟨743, 745, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_56 :
    ltS31_boxOk 2 ⟨745, 747, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_57 :
    ltS31_boxOk 2 ⟨747, 749, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_58 :
    ltS31_boxOk 2 ⟨749, 751, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_59 :
    ltS31_boxOk 2 ⟨751, 753, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_60 :
    ltS31_boxOk 2 ⟨753, 755, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_61 :
    ltS31_boxOk 2 ⟨755, 757, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_62 :
    ltS31_boxOk 2 ⟨757, 759, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_63 :
    ltS31_boxOk 2 ⟨759, 763, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_64 :
    ltS31_boxOk 2 ⟨763, 767, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_65 :
    ltS31_boxOk 2 ⟨767, 771, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_66 :
    ltS31_boxOk 2 ⟨771, 775, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_67 :
    ltS31_boxOk 2 ⟨775, 779, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_68 :
    ltS31_boxOk 2 ⟨779, 783, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_69 :
    ltS31_boxOk 2 ⟨783, 791, 128, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_70 :
    ltS31_boxOk 2 ⟨791, 799, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_71 :
    ltS31_boxOk 2 ⟨799, 807, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_72 :
    ltS31_boxOk 2 ⟨807, 815, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_73 :
    ltS31_boxOk 2 ⟨815, 823, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_74 :
    ltS31_boxOk 2 ⟨823, 831, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_75 :
    ltS31_boxOk 2 ⟨831, 839, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_76 :
    ltS31_boxOk 2 ⟨839, 847, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_77 :
    ltS31_boxOk 2 ⟨847, 863, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_78 :
    ltS31_boxOk 2 ⟨863, 879, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_79 :
    ltS31_boxOk 2 ⟨879, 895, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_80 :
    ltS31_boxOk 2 ⟨895, 911, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_81 :
    ltS31_boxOk 2 ⟨911, 927, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_82 :
    ltS31_boxOk 2 ⟨927, 943, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_83 :
    ltS31_boxOk 2 ⟨943, 959, 128, 33, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_84 :
    ltS31_boxOk 2 ⟨959, 975, 128, 33, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_85 :
    ltS31_boxOk 2 ⟨975, 991, 128, 33, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_86 :
    ltS31_boxOk 2 ⟨991, 1023, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_87 :
    ltS31_boxOk 2 ⟨1023, 1055, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_88 :
    ltS31_boxOk 2 ⟨1055, 1087, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_89 :
    ltS31_boxOk 2 ⟨1087, 1119, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_90 :
    ltS31_boxOk 2 ⟨1119, 1151, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_91 :
    ltS31_boxOk 2 ⟨1151, 1183, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_92 :
    ltS31_boxOk 2 ⟨1183, 1215, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_93 :
    ltS31_boxOk 2 ⟨1215, 1247, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_94 :
    ltS31_boxOk 2 ⟨1247, 1279, 128, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_95 :
    ltS31_boxOk 2 ⟨1279, 1311, 128, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_96 :
    ltS31_boxOk 2 ⟨1311, 1375, 128, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_97 :
    ltS31_boxOk 2 ⟨1375, 1439, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_98 :
    ltS31_boxOk 2 ⟨1439, 1503, 128, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_99 :
    ltS31_boxOk 2 ⟨1503, 1567, 128, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_100 :
    ltS31_boxOk 2 ⟨1567, 1631, 128, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_101 :
    ltS31_boxOk 2 ⟨1631, 1695, 128, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_102 :
    ltS31_boxOk 2 ⟨1695, 1759, 128, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_103 :
    ltS31_boxOk 2 ⟨1759, 1823, 128, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_104 :
    ltS31_boxOk 2 ⟨1823, 1887, 128, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_105 :
    ltS31_boxOk 2 ⟨1887, 1951, 128, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_106 :
    ltS31_boxOk 2 ⟨1951, 2015, 128, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_107 :
    ltS31_boxOk 2 ⟨2015, 2079, 128, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_108 :
    ltS31_boxOk 2 ⟨2079, 2143, 128, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_109 :
    ltS31_boxOk 2 ⟨2143, 2271, 128, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_110 :
    ltS31_boxOk 2 ⟨2271, 2399, 128, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_111 :
    ltS31_boxOk 2 ⟨2399, 2527, 128, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_112 :
    ltS31_boxOk 2 ⟨2527, 2655, 128, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_113 :
    ltS31_boxOk 2 ⟨2655, 2783, 128, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_114 :
    ltS31_boxOk 2 ⟨2783, 2911, 128, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_115 :
    ltS31_boxOk 2 ⟨2911, 3039, 128, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_116 :
    ltS31_boxOk 2 ⟨3039, 3167, 128, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_117 :
    ltS31_boxOk 2 ⟨3167, 3295, 128, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_118 :
    ltS31_boxOk 2 ⟨3295, 3423, 128, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_119 :
    ltS31_boxOk 2 ⟨3423, 3551, 128, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_120 :
    ltS31_boxOk 2 ⟨3551, 3679, 128, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_121 :
    ltS31_boxOk 2 ⟨3679, 3807, 128, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_122 :
    ltS31_boxOk 2 ⟨3807, 4063, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_123 :
    ltS31_boxOk 2 ⟨4063, 4319, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_124 :
    ltS31_boxOk 2 ⟨4319, 4575, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_125 :
    ltS31_boxOk 2 ⟨4575, 4831, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_126 :
    ltS31_boxOk 2 ⟨4831, 5087, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_127 :
    ltS31_boxOk 2 ⟨5087, 5343, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_128 :
    ltS31_boxOk 2 ⟨5343, 5599, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_129 :
    ltS31_boxOk 2 ⟨5599, 5855, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_130 :
    ltS31_boxOk 2 ⟨5855, 6111, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_131 :
    ltS31_boxOk 2 ⟨6111, 6367, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_132 :
    ltS31_boxOk 2 ⟨6367, 6623, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_133 :
    ltS31_boxOk 2 ⟨6623, 6879, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_134 :
    ltS31_boxOk 2 ⟨6879, 7135, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_135 :
    ltS31_boxOk 2 ⟨7135, 7647, 128, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_136 :
    ltS31_boxOk 2 ⟨7647, 8159, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_137 :
    ltS31_boxOk 2 ⟨8159, 8671, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_138 :
    ltS31_boxOk 2 ⟨8671, 9216, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      2 72 1
      753 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      2 72 1
      3 1 (ltS31_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_59 <|
  hr
private theorem ltS31_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      2 72 1
      3551 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      2 72 1
      753 128 (ltS31_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_119 <|
  hr
private theorem ltS31_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      2 72 1
      3551 128 ltS31_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp2_138 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS31_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      2 72 1
      3 1 ltS31_sp2_boxes = true :=
  ltS31_sp2_ok_s0 <|
  ltS31_sp2_ok_s1 <|
  ltS31_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
