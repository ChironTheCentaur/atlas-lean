/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210aCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5045, 0.5060] x [1.0900, 1.09625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm210a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210a_ev4_0 :
    lm210a_evBoxOk 4 ⟨640, 641, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_1 :
    lm210a_evBoxOk 4 ⟨641, 643, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_2 :
    lm210a_evBoxOk 4 ⟨643, 647, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_3 :
    lm210a_evBoxOk 4 ⟨647, 651, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_4 :
    lm210a_evBoxOk 4 ⟨651, 659, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_5 :
    lm210a_evBoxOk 4 ⟨659, 667, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_6 :
    lm210a_evBoxOk 4 ⟨667, 671, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_7 :
    lm210a_evBoxOk 4 ⟨671, 675, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_8 :
    lm210a_evBoxOk 4 ⟨675, 679, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_9 :
    lm210a_evBoxOk 4 ⟨679, 683, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_10 :
    lm210a_evBoxOk 4 ⟨683, 687, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_11 :
    lm210a_evBoxOk 4 ⟨687, 691, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_12 :
    lm210a_evBoxOk 4 ⟨691, 695, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_13 :
    lm210a_evBoxOk 4 ⟨695, 699, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_14 :
    lm210a_evBoxOk 4 ⟨699, 703, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_15 :
    lm210a_evBoxOk 4 ⟨703, 707, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_16 :
    lm210a_evBoxOk 4 ⟨707, 711, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_17 :
    lm210a_evBoxOk 4 ⟨711, 715, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_18 :
    lm210a_evBoxOk 4 ⟨715, 717, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_19 :
    lm210a_evBoxOk 4 ⟨717, 719, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_20 :
    lm210a_evBoxOk 4 ⟨719, 721, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_21 :
    lm210a_evBoxOk 4 ⟨721, 723, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_22 :
    lm210a_evBoxOk 4 ⟨723, 725, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_23 :
    lm210a_evBoxOk 4 ⟨725, 727, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_24 :
    lm210a_evBoxOk 4 ⟨727, 729, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_25 :
    lm210a_evBoxOk 4 ⟨729, 731, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_26 :
    lm210a_evBoxOk 4 ⟨731, 733, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_27 :
    lm210a_evBoxOk 4 ⟨733, 735, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_28 :
    lm210a_evBoxOk 4 ⟨735, 737, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_29 :
    lm210a_evBoxOk 4 ⟨737, 739, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_30 :
    lm210a_evBoxOk 4 ⟨739, 743, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_31 :
    lm210a_evBoxOk 4 ⟨743, 747, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_32 :
    lm210a_evBoxOk 4 ⟨747, 751, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_33 :
    lm210a_evBoxOk 4 ⟨751, 755, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_34 :
    lm210a_evBoxOk 4 ⟨755, 759, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_35 :
    lm210a_evBoxOk 4 ⟨759, 763, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_36 :
    lm210a_evBoxOk 4 ⟨763, 767, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_37 :
    lm210a_evBoxOk 4 ⟨767, 771, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_38 :
    lm210a_evBoxOk 4 ⟨771, 775, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_39 :
    lm210a_evBoxOk 4 ⟨775, 779, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_40 :
    lm210a_evBoxOk 4 ⟨779, 783, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_41 :
    lm210a_evBoxOk 4 ⟨783, 787, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_42 :
    lm210a_evBoxOk 4 ⟨787, 791, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_43 :
    lm210a_evBoxOk 4 ⟨791, 795, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_44 :
    lm210a_evBoxOk 4 ⟨795, 799, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_45 :
    lm210a_evBoxOk 4 ⟨799, 807, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_46 :
    lm210a_evBoxOk 4 ⟨807, 815, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_47 :
    lm210a_evBoxOk 4 ⟨815, 823, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_48 :
    lm210a_evBoxOk 4 ⟨823, 831, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_49 :
    lm210a_evBoxOk 4 ⟨831, 839, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_50 :
    lm210a_evBoxOk 4 ⟨839, 847, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_51 :
    lm210a_evBoxOk 4 ⟨847, 855, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_52 :
    lm210a_evBoxOk 4 ⟨855, 863, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_53 :
    lm210a_evBoxOk 4 ⟨863, 871, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_54 :
    lm210a_evBoxOk 4 ⟨871, 879, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_55 :
    lm210a_evBoxOk 4 ⟨879, 887, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_56 :
    lm210a_evBoxOk 4 ⟨887, 895, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_57 :
    lm210a_evBoxOk 4 ⟨895, 903, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_58 :
    lm210a_evBoxOk 4 ⟨903, 911, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_59 :
    lm210a_evBoxOk 4 ⟨911, 919, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_60 :
    lm210a_evBoxOk 4 ⟨919, 927, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_61 :
    lm210a_evBoxOk 4 ⟨927, 935, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_62 :
    lm210a_evBoxOk 4 ⟨935, 943, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_63 :
    lm210a_evBoxOk 4 ⟨943, 951, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_64 :
    lm210a_evBoxOk 4 ⟨951, 959, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_65 :
    lm210a_evBoxOk 4 ⟨959, 967, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_66 :
    lm210a_evBoxOk 4 ⟨967, 975, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_67 :
    lm210a_evBoxOk 4 ⟨975, 983, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_68 :
    lm210a_evBoxOk 4 ⟨983, 991, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_69 :
    lm210a_evBoxOk 4 ⟨991, 999, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_70 :
    lm210a_evBoxOk 4 ⟨999, 1007, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_71 :
    lm210a_evBoxOk 4 ⟨1007, 1015, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_72 :
    lm210a_evBoxOk 4 ⟨1015, 1023, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_73 :
    lm210a_evBoxOk 4 ⟨1023, 1031, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_74 :
    lm210a_evBoxOk 4 ⟨1031, 1039, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_75 :
    lm210a_evBoxOk 4 ⟨1039, 1047, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_76 :
    lm210a_evBoxOk 4 ⟨1047, 1055, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_77 :
    lm210a_evBoxOk 4 ⟨1055, 1063, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_78 :
    lm210a_evBoxOk 4 ⟨1063, 1071, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_79 :
    lm210a_evBoxOk 4 ⟨1071, 1079, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_80 :
    lm210a_evBoxOk 4 ⟨1079, 1095, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_81 :
    lm210a_evBoxOk 4 ⟨1095, 1111, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_82 :
    lm210a_evBoxOk 4 ⟨1111, 1127, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_83 :
    lm210a_evBoxOk 4 ⟨1127, 1143, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_84 :
    lm210a_evBoxOk 4 ⟨1143, 1159, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_85 :
    lm210a_evBoxOk 4 ⟨1159, 1175, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_86 :
    lm210a_evBoxOk 4 ⟨1175, 1191, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_87 :
    lm210a_evBoxOk 4 ⟨1191, 1207, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_88 :
    lm210a_evBoxOk 4 ⟨1207, 1223, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_89 :
    lm210a_evBoxOk 4 ⟨1223, 1239, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_90 :
    lm210a_evBoxOk 4 ⟨1239, 1255, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_91 :
    lm210a_evBoxOk 4 ⟨1255, 1271, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_92 :
    lm210a_evBoxOk 4 ⟨1271, 1287, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_93 :
    lm210a_evBoxOk 4 ⟨1287, 1303, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_94 :
    lm210a_evBoxOk 4 ⟨1303, 1319, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_95 :
    lm210a_evBoxOk 4 ⟨1319, 1335, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_96 :
    lm210a_evBoxOk 4 ⟨1335, 1351, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_97 :
    lm210a_evBoxOk 4 ⟨1351, 1367, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_98 :
    lm210a_evBoxOk 4 ⟨1367, 1399, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_99 :
    lm210a_evBoxOk 4 ⟨1399, 1431, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_100 :
    lm210a_evBoxOk 4 ⟨1431, 1463, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_101 :
    lm210a_evBoxOk 4 ⟨1463, 1495, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_102 :
    lm210a_evBoxOk 4 ⟨1495, 1527, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_103 :
    lm210a_evBoxOk 4 ⟨1527, 1559, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_104 :
    lm210a_evBoxOk 4 ⟨1559, 1591, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_105 :
    lm210a_evBoxOk 4 ⟨1591, 1623, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_106 :
    lm210a_evBoxOk 4 ⟨1623, 1655, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_107 :
    lm210a_evBoxOk 4 ⟨1655, 1687, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_108 :
    lm210a_evBoxOk 4 ⟨1687, 1719, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_109 :
    lm210a_evBoxOk 4 ⟨1719, 1751, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_110 :
    lm210a_evBoxOk 4 ⟨1751, 1783, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_111 :
    lm210a_evBoxOk 4 ⟨1783, 1815, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_112 :
    lm210a_evBoxOk 4 ⟨1815, 1847, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_113 :
    lm210a_evBoxOk 4 ⟨1847, 1879, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_114 :
    lm210a_evBoxOk 4 ⟨1879, 1943, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_115 :
    lm210a_evBoxOk 4 ⟨1943, 2007, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_116 :
    lm210a_evBoxOk 4 ⟨2007, 2071, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_117 :
    lm210a_evBoxOk 4 ⟨2071, 2135, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_118 :
    lm210a_evBoxOk 4 ⟨2135, 2199, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_119 :
    lm210a_evBoxOk 4 ⟨2199, 2263, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_120 :
    lm210a_evBoxOk 4 ⟨2263, 2327, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_121 :
    lm210a_evBoxOk 4 ⟨2327, 2391, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_122 :
    lm210a_evBoxOk 4 ⟨2391, 2455, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_123 :
    lm210a_evBoxOk 4 ⟨2455, 2519, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_124 :
    lm210a_evBoxOk 4 ⟨2519, 2583, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_125 :
    lm210a_evBoxOk 4 ⟨2583, 2647, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_126 :
    lm210a_evBoxOk 4 ⟨2647, 2711, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_127 :
    lm210a_evBoxOk 4 ⟨2711, 2775, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_128 :
    lm210a_evBoxOk 4 ⟨2775, 2839, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_129 :
    lm210a_evBoxOk 4 ⟨2839, 2903, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_130 :
    lm210a_evBoxOk 4 ⟨2903, 3031, 128, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_131 :
    lm210a_evBoxOk 4 ⟨3031, 3159, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_132 :
    lm210a_evBoxOk 4 ⟨3159, 3287, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_133 :
    lm210a_evBoxOk 4 ⟨3287, 3415, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_134 :
    lm210a_evBoxOk 4 ⟨3415, 3543, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_135 :
    lm210a_evBoxOk 4 ⟨3543, 3671, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_136 :
    lm210a_evBoxOk 4 ⟨3671, 3799, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_137 :
    lm210a_evBoxOk 4 ⟨3799, 3927, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_138 :
    lm210a_evBoxOk 4 ⟨3927, 4055, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_139 :
    lm210a_evBoxOk 4 ⟨4055, 4183, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_140 :
    lm210a_evBoxOk 4 ⟨4183, 4311, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_141 :
    lm210a_evBoxOk 4 ⟨4311, 4439, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_142 :
    lm210a_evBoxOk 4 ⟨4439, 4567, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_143 :
    lm210a_evBoxOk 4 ⟨4567, 4695, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_144 :
    lm210a_evBoxOk 4 ⟨4695, 4823, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_145 :
    lm210a_evBoxOk 4 ⟨4823, 4951, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_146 :
    lm210a_evBoxOk 4 ⟨4951, 5120, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      4 40 1
      919 128 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      4 40 1
      5 1 (lm210a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_59 <|
  hr
private theorem lm210a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      4 40 1
      2263 128 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      4 40 1
      919 128 (lm210a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_119 <|
  hr
private theorem lm210a_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      4 40 1
      2263 128 lm210a_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev4_146 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm210a_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      4 40 1
      5 1 lm210a_ev4_boxes = true :=
  lm210a_ev4_ok_s0 <|
  lm210a_ev4_ok_s1 <|
  lm210a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
