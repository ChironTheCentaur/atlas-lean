/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11bbCore

/-!
# Mixed Even Chunk 2 for `[0.5085,0.509]x[1.268125,1.27]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4hi_11bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11bb_ev4_0 :
    m4hi_11bb_evBoxOk 4 ⟨640, 641, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_1 :
    m4hi_11bb_evBoxOk 4 ⟨641, 643, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_2 :
    m4hi_11bb_evBoxOk 4 ⟨643, 647, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_3 :
    m4hi_11bb_evBoxOk 4 ⟨647, 655, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_4 :
    m4hi_11bb_evBoxOk 4 ⟨655, 663, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_5 :
    m4hi_11bb_evBoxOk 4 ⟨663, 671, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_6 :
    m4hi_11bb_evBoxOk 4 ⟨671, 679, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_7 :
    m4hi_11bb_evBoxOk 4 ⟨679, 687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_8 :
    m4hi_11bb_evBoxOk 4 ⟨687, 695, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_9 :
    m4hi_11bb_evBoxOk 4 ⟨695, 703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_10 :
    m4hi_11bb_evBoxOk 4 ⟨703, 711, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_11 :
    m4hi_11bb_evBoxOk 4 ⟨711, 719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_12 :
    m4hi_11bb_evBoxOk 4 ⟨719, 727, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_13 :
    m4hi_11bb_evBoxOk 4 ⟨727, 735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_14 :
    m4hi_11bb_evBoxOk 4 ⟨735, 743, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_15 :
    m4hi_11bb_evBoxOk 4 ⟨743, 751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_16 :
    m4hi_11bb_evBoxOk 4 ⟨751, 759, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_17 :
    m4hi_11bb_evBoxOk 4 ⟨759, 767, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_18 :
    m4hi_11bb_evBoxOk 4 ⟨767, 775, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_19 :
    m4hi_11bb_evBoxOk 4 ⟨775, 783, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_20 :
    m4hi_11bb_evBoxOk 4 ⟨783, 791, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_21 :
    m4hi_11bb_evBoxOk 4 ⟨791, 799, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_22 :
    m4hi_11bb_evBoxOk 4 ⟨799, 807, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_23 :
    m4hi_11bb_evBoxOk 4 ⟨807, 815, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_24 :
    m4hi_11bb_evBoxOk 4 ⟨815, 823, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_25 :
    m4hi_11bb_evBoxOk 4 ⟨823, 831, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_26 :
    m4hi_11bb_evBoxOk 4 ⟨831, 839, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_27 :
    m4hi_11bb_evBoxOk 4 ⟨839, 847, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_28 :
    m4hi_11bb_evBoxOk 4 ⟨847, 855, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_29 :
    m4hi_11bb_evBoxOk 4 ⟨855, 863, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_30 :
    m4hi_11bb_evBoxOk 4 ⟨863, 871, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_31 :
    m4hi_11bb_evBoxOk 4 ⟨871, 879, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_32 :
    m4hi_11bb_evBoxOk 4 ⟨879, 887, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_33 :
    m4hi_11bb_evBoxOk 4 ⟨887, 895, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_34 :
    m4hi_11bb_evBoxOk 4 ⟨895, 903, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_35 :
    m4hi_11bb_evBoxOk 4 ⟨903, 911, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_36 :
    m4hi_11bb_evBoxOk 4 ⟨911, 919, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_37 :
    m4hi_11bb_evBoxOk 4 ⟨919, 923, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_38 :
    m4hi_11bb_evBoxOk 4 ⟨923, 927, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_39 :
    m4hi_11bb_evBoxOk 4 ⟨927, 931, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_40 :
    m4hi_11bb_evBoxOk 4 ⟨931, 935, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_41 :
    m4hi_11bb_evBoxOk 4 ⟨935, 939, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_42 :
    m4hi_11bb_evBoxOk 4 ⟨939, 943, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_43 :
    m4hi_11bb_evBoxOk 4 ⟨943, 947, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_44 :
    m4hi_11bb_evBoxOk 4 ⟨947, 951, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_45 :
    m4hi_11bb_evBoxOk 4 ⟨951, 955, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_46 :
    m4hi_11bb_evBoxOk 4 ⟨955, 959, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_47 :
    m4hi_11bb_evBoxOk 4 ⟨959, 963, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_48 :
    m4hi_11bb_evBoxOk 4 ⟨963, 965, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_49 :
    m4hi_11bb_evBoxOk 4 ⟨965, 967, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_50 :
    m4hi_11bb_evBoxOk 4 ⟨967, 969, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_51 :
    m4hi_11bb_evBoxOk 4 ⟨969, 971, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_52 :
    m4hi_11bb_evBoxOk 4 ⟨971, 973, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_53 :
    m4hi_11bb_evBoxOk 4 ⟨973, 975, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_54 :
    m4hi_11bb_evBoxOk 4 ⟨975, 977, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_55 :
    m4hi_11bb_evBoxOk 4 ⟨977, 979, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_56 :
    m4hi_11bb_evBoxOk 4 ⟨979, 983, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_57 :
    m4hi_11bb_evBoxOk 4 ⟨983, 987, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_58 :
    m4hi_11bb_evBoxOk 4 ⟨987, 991, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_59 :
    m4hi_11bb_evBoxOk 4 ⟨991, 995, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_60 :
    m4hi_11bb_evBoxOk 4 ⟨995, 999, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_61 :
    m4hi_11bb_evBoxOk 4 ⟨999, 1003, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_62 :
    m4hi_11bb_evBoxOk 4 ⟨1003, 1007, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_63 :
    m4hi_11bb_evBoxOk 4 ⟨1007, 1011, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_64 :
    m4hi_11bb_evBoxOk 4 ⟨1011, 1015, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_65 :
    m4hi_11bb_evBoxOk 4 ⟨1015, 1023, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_66 :
    m4hi_11bb_evBoxOk 4 ⟨1023, 1031, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_67 :
    m4hi_11bb_evBoxOk 4 ⟨1031, 1039, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_68 :
    m4hi_11bb_evBoxOk 4 ⟨1039, 1047, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_69 :
    m4hi_11bb_evBoxOk 4 ⟨1047, 1055, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_70 :
    m4hi_11bb_evBoxOk 4 ⟨1055, 1063, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_71 :
    m4hi_11bb_evBoxOk 4 ⟨1063, 1071, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_72 :
    m4hi_11bb_evBoxOk 4 ⟨1071, 1079, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_73 :
    m4hi_11bb_evBoxOk 4 ⟨1079, 1087, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_74 :
    m4hi_11bb_evBoxOk 4 ⟨1087, 1095, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_75 :
    m4hi_11bb_evBoxOk 4 ⟨1095, 1111, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_76 :
    m4hi_11bb_evBoxOk 4 ⟨1111, 1127, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_77 :
    m4hi_11bb_evBoxOk 4 ⟨1127, 1143, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_78 :
    m4hi_11bb_evBoxOk 4 ⟨1143, 1159, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_79 :
    m4hi_11bb_evBoxOk 4 ⟨1159, 1175, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_80 :
    m4hi_11bb_evBoxOk 4 ⟨1175, 1191, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_81 :
    m4hi_11bb_evBoxOk 4 ⟨1191, 1207, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_82 :
    m4hi_11bb_evBoxOk 4 ⟨1207, 1223, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_83 :
    m4hi_11bb_evBoxOk 4 ⟨1223, 1239, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_84 :
    m4hi_11bb_evBoxOk 4 ⟨1239, 1255, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_85 :
    m4hi_11bb_evBoxOk 4 ⟨1255, 1271, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_86 :
    m4hi_11bb_evBoxOk 4 ⟨1271, 1287, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_87 :
    m4hi_11bb_evBoxOk 4 ⟨1287, 1319, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_88 :
    m4hi_11bb_evBoxOk 4 ⟨1319, 1351, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_89 :
    m4hi_11bb_evBoxOk 4 ⟨1351, 1383, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_90 :
    m4hi_11bb_evBoxOk 4 ⟨1383, 1415, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_91 :
    m4hi_11bb_evBoxOk 4 ⟨1415, 1447, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_92 :
    m4hi_11bb_evBoxOk 4 ⟨1447, 1479, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_93 :
    m4hi_11bb_evBoxOk 4 ⟨1479, 1511, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_94 :
    m4hi_11bb_evBoxOk 4 ⟨1511, 1543, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_95 :
    m4hi_11bb_evBoxOk 4 ⟨1543, 1575, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_96 :
    m4hi_11bb_evBoxOk 4 ⟨1575, 1607, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_97 :
    m4hi_11bb_evBoxOk 4 ⟨1607, 1639, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_98 :
    m4hi_11bb_evBoxOk 4 ⟨1639, 1671, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_99 :
    m4hi_11bb_evBoxOk 4 ⟨1671, 1703, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_100 :
    m4hi_11bb_evBoxOk 4 ⟨1703, 1767, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_101 :
    m4hi_11bb_evBoxOk 4 ⟨1767, 1831, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_102 :
    m4hi_11bb_evBoxOk 4 ⟨1831, 1895, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_103 :
    m4hi_11bb_evBoxOk 4 ⟨1895, 1959, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_104 :
    m4hi_11bb_evBoxOk 4 ⟨1959, 2023, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_105 :
    m4hi_11bb_evBoxOk 4 ⟨2023, 2087, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_106 :
    m4hi_11bb_evBoxOk 4 ⟨2087, 2151, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_107 :
    m4hi_11bb_evBoxOk 4 ⟨2151, 2215, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_108 :
    m4hi_11bb_evBoxOk 4 ⟨2215, 2279, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_109 :
    m4hi_11bb_evBoxOk 4 ⟨2279, 2343, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_110 :
    m4hi_11bb_evBoxOk 4 ⟨2343, 2407, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_111 :
    m4hi_11bb_evBoxOk 4 ⟨2407, 2471, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_112 :
    m4hi_11bb_evBoxOk 4 ⟨2471, 2535, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_113 :
    m4hi_11bb_evBoxOk 4 ⟨2535, 2599, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_114 :
    m4hi_11bb_evBoxOk 4 ⟨2599, 2663, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_115 :
    m4hi_11bb_evBoxOk 4 ⟨2663, 2791, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_116 :
    m4hi_11bb_evBoxOk 4 ⟨2791, 2919, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_117 :
    m4hi_11bb_evBoxOk 4 ⟨2919, 3047, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_118 :
    m4hi_11bb_evBoxOk 4 ⟨3047, 3175, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_119 :
    m4hi_11bb_evBoxOk 4 ⟨3175, 3303, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_120 :
    m4hi_11bb_evBoxOk 4 ⟨3303, 3431, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_121 :
    m4hi_11bb_evBoxOk 4 ⟨3431, 3559, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_122 :
    m4hi_11bb_evBoxOk 4 ⟨3559, 3687, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_123 :
    m4hi_11bb_evBoxOk 4 ⟨3687, 3815, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_124 :
    m4hi_11bb_evBoxOk 4 ⟨3815, 3943, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_125 :
    m4hi_11bb_evBoxOk 4 ⟨3943, 4071, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_126 :
    m4hi_11bb_evBoxOk 4 ⟨4071, 4199, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_127 :
    m4hi_11bb_evBoxOk 4 ⟨4199, 4327, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_128 :
    m4hi_11bb_evBoxOk 4 ⟨4327, 4455, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_129 :
    m4hi_11bb_evBoxOk 4 ⟨4455, 4583, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_130 :
    m4hi_11bb_evBoxOk 4 ⟨4583, 4711, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_131 :
    m4hi_11bb_evBoxOk 4 ⟨4711, 4839, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_132 :
    m4hi_11bb_evBoxOk 4 ⟨4839, 5095, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_133 :
    m4hi_11bb_evBoxOk 4 ⟨5095, 5120, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_m11 m4hi_11bb_m12 m4hi_11bb_m22
      m4hi_11bb_m11Col m4hi_11bb_m12Col m4hi_11bb_m22Col
      m4hi_11bb_hsI m4hi_11bb_hσI m4hi_11bb_heI
      4 40 1
      995 128 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_m11 m4hi_11bb_m12 m4hi_11bb_m22
      m4hi_11bb_m11Col m4hi_11bb_m12Col m4hi_11bb_m22Col
      m4hi_11bb_hsI m4hi_11bb_hσI m4hi_11bb_heI
      4 40 1
      5 1 (m4hi_11bb_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_59 <|
  hr
private theorem m4hi_11bb_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_m11 m4hi_11bb_m12 m4hi_11bb_m22
      m4hi_11bb_m11Col m4hi_11bb_m12Col m4hi_11bb_m22Col
      m4hi_11bb_hsI m4hi_11bb_hσI m4hi_11bb_heI
      4 40 1
      3303 128 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_m11 m4hi_11bb_m12 m4hi_11bb_m22
      m4hi_11bb_m11Col m4hi_11bb_m12Col m4hi_11bb_m22Col
      m4hi_11bb_hsI m4hi_11bb_hσI m4hi_11bb_heI
      4 40 1
      995 128 (m4hi_11bb_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_119 <|
  hr
private theorem m4hi_11bb_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_m11 m4hi_11bb_m12 m4hi_11bb_m22
      m4hi_11bb_m11Col m4hi_11bb_m12Col m4hi_11bb_m22Col
      m4hi_11bb_hsI m4hi_11bb_hσI m4hi_11bb_heI
      4 40 1
      3303 128 m4hi_11bb_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev4_133 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_11bb_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_m11 m4hi_11bb_m12 m4hi_11bb_m22
      m4hi_11bb_m11Col m4hi_11bb_m12Col m4hi_11bb_m22Col
      m4hi_11bb_hsI m4hi_11bb_hσI m4hi_11bb_heI
      4 40 1
      5 1 m4hi_11bb_ev4_boxes = true :=
  m4hi_11bb_ev4_ok_s0 <|
  m4hi_11bb_ev4_ok_s1 <|
  m4hi_11bb_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
