/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 8 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..18]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp18_0 :
    ltS20_boxOk 18 ⟨1216, 1217, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_1 :
    ltS20_boxOk 18 ⟨1217, 1218, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_2 :
    ltS20_boxOk 18 ⟨1218, 1219, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_3 :
    ltS20_boxOk 18 ⟨1219, 1220, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_4 :
    ltS20_boxOk 18 ⟨610, 611, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_5 :
    ltS20_boxOk 18 ⟨611, 612, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_6 :
    ltS20_boxOk 18 ⟨612, 613, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_7 :
    ltS20_boxOk 18 ⟨613, 614, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_8 :
    ltS20_boxOk 18 ⟨614, 615, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_9 :
    ltS20_boxOk 18 ⟨615, 616, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_10 :
    ltS20_boxOk 18 ⟨616, 617, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_11 :
    ltS20_boxOk 18 ⟨617, 618, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_12 :
    ltS20_boxOk 18 ⟨618, 619, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_13 :
    ltS20_boxOk 18 ⟨619, 620, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_14 :
    ltS20_boxOk 18 ⟨620, 621, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_15 :
    ltS20_boxOk 18 ⟨621, 622, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_16 :
    ltS20_boxOk 18 ⟨622, 623, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_17 :
    ltS20_boxOk 18 ⟨623, 624, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_18 :
    ltS20_boxOk 18 ⟨624, 625, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_19 :
    ltS20_boxOk 18 ⟨625, 626, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_20 :
    ltS20_boxOk 18 ⟨626, 627, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_21 :
    ltS20_boxOk 18 ⟨627, 629, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_22 :
    ltS20_boxOk 18 ⟨629, 631, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_23 :
    ltS20_boxOk 18 ⟨631, 633, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_24 :
    ltS20_boxOk 18 ⟨633, 635, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_25 :
    ltS20_boxOk 18 ⟨635, 637, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_26 :
    ltS20_boxOk 18 ⟨637, 639, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_27 :
    ltS20_boxOk 18 ⟨639, 641, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_28 :
    ltS20_boxOk 18 ⟨641, 643, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_29 :
    ltS20_boxOk 18 ⟨643, 645, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_30 :
    ltS20_boxOk 18 ⟨645, 647, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_31 :
    ltS20_boxOk 18 ⟨647, 649, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_32 :
    ltS20_boxOk 18 ⟨649, 651, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_33 :
    ltS20_boxOk 18 ⟨651, 653, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_34 :
    ltS20_boxOk 18 ⟨653, 655, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_35 :
    ltS20_boxOk 18 ⟨655, 657, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_36 :
    ltS20_boxOk 18 ⟨657, 659, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_37 :
    ltS20_boxOk 18 ⟨659, 661, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_38 :
    ltS20_boxOk 18 ⟨661, 663, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_39 :
    ltS20_boxOk 18 ⟨663, 665, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_40 :
    ltS20_boxOk 18 ⟨665, 667, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_41 :
    ltS20_boxOk 18 ⟨667, 669, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_42 :
    ltS20_boxOk 18 ⟨669, 671, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_43 :
    ltS20_boxOk 18 ⟨671, 673, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_44 :
    ltS20_boxOk 18 ⟨673, 675, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_45 :
    ltS20_boxOk 18 ⟨675, 677, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_46 :
    ltS20_boxOk 18 ⟨677, 679, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_47 :
    ltS20_boxOk 18 ⟨679, 681, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_48 :
    ltS20_boxOk 18 ⟨681, 683, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_49 :
    ltS20_boxOk 18 ⟨683, 685, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_50 :
    ltS20_boxOk 18 ⟨685, 687, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_51 :
    ltS20_boxOk 18 ⟨687, 689, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_52 :
    ltS20_boxOk 18 ⟨689, 691, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_53 :
    ltS20_boxOk 18 ⟨691, 693, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_54 :
    ltS20_boxOk 18 ⟨693, 695, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_55 :
    ltS20_boxOk 18 ⟨695, 697, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_56 :
    ltS20_boxOk 18 ⟨697, 699, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_57 :
    ltS20_boxOk 18 ⟨699, 703, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_58 :
    ltS20_boxOk 18 ⟨703, 707, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_59 :
    ltS20_boxOk 18 ⟨707, 711, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_60 :
    ltS20_boxOk 18 ⟨711, 715, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_61 :
    ltS20_boxOk 18 ⟨715, 719, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_62 :
    ltS20_boxOk 18 ⟨719, 723, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_63 :
    ltS20_boxOk 18 ⟨723, 727, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_64 :
    ltS20_boxOk 18 ⟨727, 731, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_65 :
    ltS20_boxOk 18 ⟨731, 735, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_66 :
    ltS20_boxOk 18 ⟨735, 739, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_67 :
    ltS20_boxOk 18 ⟨739, 743, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_68 :
    ltS20_boxOk 18 ⟨743, 747, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_69 :
    ltS20_boxOk 18 ⟨747, 751, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_70 :
    ltS20_boxOk 18 ⟨751, 755, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_71 :
    ltS20_boxOk 18 ⟨755, 759, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_72 :
    ltS20_boxOk 18 ⟨759, 763, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_73 :
    ltS20_boxOk 18 ⟨763, 767, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_74 :
    ltS20_boxOk 18 ⟨767, 771, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_75 :
    ltS20_boxOk 18 ⟨771, 775, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_76 :
    ltS20_boxOk 18 ⟨775, 779, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_77 :
    ltS20_boxOk 18 ⟨779, 783, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_78 :
    ltS20_boxOk 18 ⟨783, 787, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_79 :
    ltS20_boxOk 18 ⟨787, 791, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_80 :
    ltS20_boxOk 18 ⟨791, 795, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_81 :
    ltS20_boxOk 18 ⟨795, 799, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_82 :
    ltS20_boxOk 18 ⟨799, 803, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_83 :
    ltS20_boxOk 18 ⟨803, 807, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_84 :
    ltS20_boxOk 18 ⟨807, 811, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_85 :
    ltS20_boxOk 18 ⟨811, 819, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_86 :
    ltS20_boxOk 18 ⟨819, 827, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_87 :
    ltS20_boxOk 18 ⟨827, 835, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_88 :
    ltS20_boxOk 18 ⟨835, 843, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_89 :
    ltS20_boxOk 18 ⟨843, 851, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_90 :
    ltS20_boxOk 18 ⟨851, 859, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_91 :
    ltS20_boxOk 18 ⟨859, 867, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_92 :
    ltS20_boxOk 18 ⟨867, 875, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_93 :
    ltS20_boxOk 18 ⟨875, 883, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_94 :
    ltS20_boxOk 18 ⟨883, 891, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_95 :
    ltS20_boxOk 18 ⟨891, 899, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_96 :
    ltS20_boxOk 18 ⟨899, 907, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_97 :
    ltS20_boxOk 18 ⟨907, 915, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_98 :
    ltS20_boxOk 18 ⟨915, 923, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_99 :
    ltS20_boxOk 18 ⟨923, 931, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_100 :
    ltS20_boxOk 18 ⟨931, 939, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_101 :
    ltS20_boxOk 18 ⟨939, 947, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_102 :
    ltS20_boxOk 18 ⟨947, 955, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_103 :
    ltS20_boxOk 18 ⟨955, 963, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_104 :
    ltS20_boxOk 18 ⟨963, 971, 32, 13, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_105 :
    ltS20_boxOk 18 ⟨971, 979, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_106 :
    ltS20_boxOk 18 ⟨979, 987, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_107 :
    ltS20_boxOk 18 ⟨987, 995, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_108 :
    ltS20_boxOk 18 ⟨995, 1011, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_109 :
    ltS20_boxOk 18 ⟨1011, 1027, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_110 :
    ltS20_boxOk 18 ⟨1027, 1043, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_111 :
    ltS20_boxOk 18 ⟨1043, 1059, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_112 :
    ltS20_boxOk 18 ⟨1059, 1075, 32, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_113 :
    ltS20_boxOk 18 ⟨1075, 1091, 32, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_114 :
    ltS20_boxOk 18 ⟨1091, 1107, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_115 :
    ltS20_boxOk 18 ⟨1107, 1123, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_116 :
    ltS20_boxOk 18 ⟨1123, 1139, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_117 :
    ltS20_boxOk 18 ⟨1139, 1155, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_118 :
    ltS20_boxOk 18 ⟨1155, 1171, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_119 :
    ltS20_boxOk 18 ⟨1171, 1187, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_120 :
    ltS20_boxOk 18 ⟨1187, 1203, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_121 :
    ltS20_boxOk 18 ⟨1203, 1219, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_122 :
    ltS20_boxOk 18 ⟨1219, 1235, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_123 :
    ltS20_boxOk 18 ⟨1235, 1251, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_124 :
    ltS20_boxOk 18 ⟨1251, 1267, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_125 :
    ltS20_boxOk 18 ⟨1267, 1283, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_126 :
    ltS20_boxOk 18 ⟨1283, 1299, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_127 :
    ltS20_boxOk 18 ⟨1299, 1315, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_128 :
    ltS20_boxOk 18 ⟨1315, 1347, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_129 :
    ltS20_boxOk 18 ⟨1347, 1379, 32, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_130 :
    ltS20_boxOk 18 ⟨1379, 1411, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_131 :
    ltS20_boxOk 18 ⟨1411, 1443, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_132 :
    ltS20_boxOk 18 ⟨1443, 1475, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_133 :
    ltS20_boxOk 18 ⟨1475, 1507, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_134 :
    ltS20_boxOk 18 ⟨1507, 1539, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_135 :
    ltS20_boxOk 18 ⟨1539, 1571, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_136 :
    ltS20_boxOk 18 ⟨1571, 1603, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_137 :
    ltS20_boxOk 18 ⟨1603, 1635, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_138 :
    ltS20_boxOk 18 ⟨1635, 1667, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_139 :
    ltS20_boxOk 18 ⟨1667, 1699, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_140 :
    ltS20_boxOk 18 ⟨1699, 1731, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_141 :
    ltS20_boxOk 18 ⟨3462, 3523, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_142 :
    ltS20_boxOk 18 ⟨3523, 3584, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp18_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      18 56 1
      711 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      18 56 1
      19 1 (ltS20_sp18_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_59 <|
  hr
private theorem ltS20_sp18_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      18 56 1
      1187 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      18 56 1
      711 32 (ltS20_sp18_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_119 <|
  hr
private theorem ltS20_sp18_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      18 56 1
      1187 32 ltS20_sp18_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp18_142 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      18 56 1
      19 1 ltS20_sp18_boxes = true :=
  ltS20_sp18_ok_s0 <|
  ltS20_sp18_ok_s1 <|
  ltS20_sp18_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
