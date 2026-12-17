/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bCore

/-!
# Single Spin Chunk 5 for `[0.51735, 0.51770] x [1.4250, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `top_0b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0b_sp12_0 :
    top_0b_boxOk 12 ⟨1664, 1665, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_1 :
    top_0b_boxOk 12 ⟨1665, 1666, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_2 :
    top_0b_boxOk 12 ⟨1666, 1667, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_3 :
    top_0b_boxOk 12 ⟨1667, 1668, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_4 :
    top_0b_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_5 :
    top_0b_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_6 :
    top_0b_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_7 :
    top_0b_boxOk 12 ⟨1671, 1672, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_8 :
    top_0b_boxOk 12 ⟨836, 837, 64, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_9 :
    top_0b_boxOk 12 ⟨837, 838, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_10 :
    top_0b_boxOk 12 ⟨838, 839, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_11 :
    top_0b_boxOk 12 ⟨839, 840, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_12 :
    top_0b_boxOk 12 ⟨840, 841, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_13 :
    top_0b_boxOk 12 ⟨841, 842, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_14 :
    top_0b_boxOk 12 ⟨842, 843, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_15 :
    top_0b_boxOk 12 ⟨843, 844, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_16 :
    top_0b_boxOk 12 ⟨844, 845, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_17 :
    top_0b_boxOk 12 ⟨845, 846, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_18 :
    top_0b_boxOk 12 ⟨846, 847, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_19 :
    top_0b_boxOk 12 ⟨847, 848, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_20 :
    top_0b_boxOk 12 ⟨848, 849, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_21 :
    top_0b_boxOk 12 ⟨849, 850, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_22 :
    top_0b_boxOk 12 ⟨850, 851, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_23 :
    top_0b_boxOk 12 ⟨851, 852, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_24 :
    top_0b_boxOk 12 ⟨852, 853, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_25 :
    top_0b_boxOk 12 ⟨853, 854, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_26 :
    top_0b_boxOk 12 ⟨854, 855, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_27 :
    top_0b_boxOk 12 ⟨855, 856, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_28 :
    top_0b_boxOk 12 ⟨856, 857, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_29 :
    top_0b_boxOk 12 ⟨857, 859, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_30 :
    top_0b_boxOk 12 ⟨859, 861, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_31 :
    top_0b_boxOk 12 ⟨861, 863, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_32 :
    top_0b_boxOk 12 ⟨863, 865, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_33 :
    top_0b_boxOk 12 ⟨865, 867, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_34 :
    top_0b_boxOk 12 ⟨867, 869, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_35 :
    top_0b_boxOk 12 ⟨869, 871, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_36 :
    top_0b_boxOk 12 ⟨871, 873, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_37 :
    top_0b_boxOk 12 ⟨873, 875, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_38 :
    top_0b_boxOk 12 ⟨875, 877, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_39 :
    top_0b_boxOk 12 ⟨877, 879, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_40 :
    top_0b_boxOk 12 ⟨879, 881, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_41 :
    top_0b_boxOk 12 ⟨881, 883, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_42 :
    top_0b_boxOk 12 ⟨883, 885, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_43 :
    top_0b_boxOk 12 ⟨885, 887, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_44 :
    top_0b_boxOk 12 ⟨887, 889, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_45 :
    top_0b_boxOk 12 ⟨889, 891, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_46 :
    top_0b_boxOk 12 ⟨891, 893, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_47 :
    top_0b_boxOk 12 ⟨893, 895, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_48 :
    top_0b_boxOk 12 ⟨895, 897, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_49 :
    top_0b_boxOk 12 ⟨897, 899, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_50 :
    top_0b_boxOk 12 ⟨899, 901, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_51 :
    top_0b_boxOk 12 ⟨901, 903, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_52 :
    top_0b_boxOk 12 ⟨903, 905, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_53 :
    top_0b_boxOk 12 ⟨905, 907, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_54 :
    top_0b_boxOk 12 ⟨907, 909, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_55 :
    top_0b_boxOk 12 ⟨909, 911, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_56 :
    top_0b_boxOk 12 ⟨911, 913, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_57 :
    top_0b_boxOk 12 ⟨913, 915, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_58 :
    top_0b_boxOk 12 ⟨915, 919, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_59 :
    top_0b_boxOk 12 ⟨919, 923, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_60 :
    top_0b_boxOk 12 ⟨923, 927, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_61 :
    top_0b_boxOk 12 ⟨927, 931, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_62 :
    top_0b_boxOk 12 ⟨931, 935, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_63 :
    top_0b_boxOk 12 ⟨935, 939, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_64 :
    top_0b_boxOk 12 ⟨939, 943, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_65 :
    top_0b_boxOk 12 ⟨943, 947, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_66 :
    top_0b_boxOk 12 ⟨947, 951, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_67 :
    top_0b_boxOk 12 ⟨951, 955, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_68 :
    top_0b_boxOk 12 ⟨955, 959, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_69 :
    top_0b_boxOk 12 ⟨959, 963, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_70 :
    top_0b_boxOk 12 ⟨963, 967, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_71 :
    top_0b_boxOk 12 ⟨967, 971, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_72 :
    top_0b_boxOk 12 ⟨971, 975, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_73 :
    top_0b_boxOk 12 ⟨975, 979, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_74 :
    top_0b_boxOk 12 ⟨979, 983, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_75 :
    top_0b_boxOk 12 ⟨983, 987, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_76 :
    top_0b_boxOk 12 ⟨987, 991, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_77 :
    top_0b_boxOk 12 ⟨991, 999, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_78 :
    top_0b_boxOk 12 ⟨999, 1007, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_79 :
    top_0b_boxOk 12 ⟨1007, 1015, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_80 :
    top_0b_boxOk 12 ⟨1015, 1023, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_81 :
    top_0b_boxOk 12 ⟨1023, 1031, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_82 :
    top_0b_boxOk 12 ⟨1031, 1039, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_83 :
    top_0b_boxOk 12 ⟨1039, 1047, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_84 :
    top_0b_boxOk 12 ⟨1047, 1055, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_85 :
    top_0b_boxOk 12 ⟨1055, 1063, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_86 :
    top_0b_boxOk 12 ⟨1063, 1071, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_87 :
    top_0b_boxOk 12 ⟨1071, 1079, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_88 :
    top_0b_boxOk 12 ⟨1079, 1087, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_89 :
    top_0b_boxOk 12 ⟨1087, 1095, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_90 :
    top_0b_boxOk 12 ⟨1095, 1103, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_91 :
    top_0b_boxOk 12 ⟨1103, 1119, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_92 :
    top_0b_boxOk 12 ⟨1119, 1135, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_93 :
    top_0b_boxOk 12 ⟨1135, 1151, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_94 :
    top_0b_boxOk 12 ⟨1151, 1167, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_95 :
    top_0b_boxOk 12 ⟨1167, 1183, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_96 :
    top_0b_boxOk 12 ⟨1183, 1199, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_97 :
    top_0b_boxOk 12 ⟨1199, 1215, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_98 :
    top_0b_boxOk 12 ⟨1215, 1231, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_99 :
    top_0b_boxOk 12 ⟨1231, 1247, 64, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_100 :
    top_0b_boxOk 12 ⟨1247, 1263, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_101 :
    top_0b_boxOk 12 ⟨1263, 1279, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_102 :
    top_0b_boxOk 12 ⟨1279, 1295, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_103 :
    top_0b_boxOk 12 ⟨1295, 1311, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_104 :
    top_0b_boxOk 12 ⟨1311, 1343, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_105 :
    top_0b_boxOk 12 ⟨1343, 1375, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_106 :
    top_0b_boxOk 12 ⟨1375, 1407, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_107 :
    top_0b_boxOk 12 ⟨1407, 1439, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_108 :
    top_0b_boxOk 12 ⟨1439, 1471, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_109 :
    top_0b_boxOk 12 ⟨1471, 1503, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_110 :
    top_0b_boxOk 12 ⟨1503, 1535, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_111 :
    top_0b_boxOk 12 ⟨1535, 1567, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_112 :
    top_0b_boxOk 12 ⟨1567, 1599, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_113 :
    top_0b_boxOk 12 ⟨1599, 1631, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_114 :
    top_0b_boxOk 12 ⟨1631, 1663, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_115 :
    top_0b_boxOk 12 ⟨1663, 1695, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_116 :
    top_0b_boxOk 12 ⟨1695, 1759, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_117 :
    top_0b_boxOk 12 ⟨1759, 1823, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_118 :
    top_0b_boxOk 12 ⟨1823, 1887, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_119 :
    top_0b_boxOk 12 ⟨1887, 1951, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_120 :
    top_0b_boxOk 12 ⟨1951, 2015, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_121 :
    top_0b_boxOk 12 ⟨2015, 2079, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_122 :
    top_0b_boxOk 12 ⟨2079, 2143, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_123 :
    top_0b_boxOk 12 ⟨2143, 2207, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_124 :
    top_0b_boxOk 12 ⟨2207, 2271, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_125 :
    top_0b_boxOk 12 ⟨2271, 2335, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_126 :
    top_0b_boxOk 12 ⟨2335, 2399, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_127 :
    top_0b_boxOk 12 ⟨2399, 2463, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_128 :
    top_0b_boxOk 12 ⟨2463, 2591, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_129 :
    top_0b_boxOk 12 ⟨2591, 2719, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_130 :
    top_0b_boxOk 12 ⟨2719, 2847, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_131 :
    top_0b_boxOk 12 ⟨2847, 2975, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_132 :
    top_0b_boxOk 12 ⟨2975, 3103, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_133 :
    top_0b_boxOk 12 ⟨3103, 3231, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_134 :
    top_0b_boxOk 12 ⟨3231, 3359, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_135 :
    top_0b_boxOk 12 ⟨3359, 3487, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_136 :
    top_0b_boxOk 12 ⟨3487, 3615, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_137 :
    top_0b_boxOk 12 ⟨3615, 3840, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      12 60 1
      923 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      12 60 1
      13 1 (top_0b_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_59 <|
  hr
private theorem top_0b_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      12 60 1
      1951 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      12 60 1
      923 64 (top_0b_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_119 <|
  hr
private theorem top_0b_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      12 60 1
      1951 64 top_0b_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp12_137 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_0b_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      12 60 1
      13 1 top_0b_sp12_boxes = true :=
  top_0b_sp12_ok_s0 <|
  top_0b_sp12_ok_s1 <|
  top_0b_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
