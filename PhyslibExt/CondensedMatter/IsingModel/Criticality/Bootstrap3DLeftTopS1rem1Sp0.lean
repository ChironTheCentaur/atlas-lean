/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem1Core

/-!
# Single Spin Chunk 0 for `[0.50225, 0.502625] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS1rem1` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem1_sp2_0 :
    ltS1rem1_boxOk 2 ⟨384, 385, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_1 :
    ltS1rem1_boxOk 2 ⟨385, 387, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_2 :
    ltS1rem1_boxOk 2 ⟨387, 391, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_3 :
    ltS1rem1_boxOk 2 ⟨391, 399, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_4 :
    ltS1rem1_boxOk 2 ⟨399, 407, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_5 :
    ltS1rem1_boxOk 2 ⟨407, 415, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_6 :
    ltS1rem1_boxOk 2 ⟨415, 423, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_7 :
    ltS1rem1_boxOk 2 ⟨423, 439, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_8 :
    ltS1rem1_boxOk 2 ⟨439, 455, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_9 :
    ltS1rem1_boxOk 2 ⟨455, 471, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_10 :
    ltS1rem1_boxOk 2 ⟨471, 487, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_11 :
    ltS1rem1_boxOk 2 ⟨487, 503, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_12 :
    ltS1rem1_boxOk 2 ⟨503, 519, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_13 :
    ltS1rem1_boxOk 2 ⟨519, 535, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_14 :
    ltS1rem1_boxOk 2 ⟨535, 551, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_15 :
    ltS1rem1_boxOk 2 ⟨551, 567, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_16 :
    ltS1rem1_boxOk 2 ⟨567, 583, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_17 :
    ltS1rem1_boxOk 2 ⟨583, 599, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_18 :
    ltS1rem1_boxOk 2 ⟨599, 615, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_19 :
    ltS1rem1_boxOk 2 ⟨615, 631, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_20 :
    ltS1rem1_boxOk 2 ⟨631, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_21 :
    ltS1rem1_boxOk 2 ⟨647, 663, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_22 :
    ltS1rem1_boxOk 2 ⟨663, 671, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_23 :
    ltS1rem1_boxOk 2 ⟨671, 679, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_24 :
    ltS1rem1_boxOk 2 ⟨679, 687, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_25 :
    ltS1rem1_boxOk 2 ⟨687, 695, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_26 :
    ltS1rem1_boxOk 2 ⟨695, 703, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_27 :
    ltS1rem1_boxOk 2 ⟨703, 711, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_28 :
    ltS1rem1_boxOk 2 ⟨711, 719, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_29 :
    ltS1rem1_boxOk 2 ⟨719, 727, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_30 :
    ltS1rem1_boxOk 2 ⟨727, 735, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_31 :
    ltS1rem1_boxOk 2 ⟨735, 743, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_32 :
    ltS1rem1_boxOk 2 ⟨743, 751, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_33 :
    ltS1rem1_boxOk 2 ⟨751, 759, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_34 :
    ltS1rem1_boxOk 2 ⟨759, 767, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_35 :
    ltS1rem1_boxOk 2 ⟨767, 771, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_36 :
    ltS1rem1_boxOk 2 ⟨771, 775, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_37 :
    ltS1rem1_boxOk 2 ⟨775, 779, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_38 :
    ltS1rem1_boxOk 2 ⟨779, 783, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_39 :
    ltS1rem1_boxOk 2 ⟨783, 787, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_40 :
    ltS1rem1_boxOk 2 ⟨787, 791, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_41 :
    ltS1rem1_boxOk 2 ⟨791, 795, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_42 :
    ltS1rem1_boxOk 2 ⟨795, 799, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_43 :
    ltS1rem1_boxOk 2 ⟨799, 803, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_44 :
    ltS1rem1_boxOk 2 ⟨803, 807, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_45 :
    ltS1rem1_boxOk 2 ⟨807, 811, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_46 :
    ltS1rem1_boxOk 2 ⟨811, 815, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_47 :
    ltS1rem1_boxOk 2 ⟨815, 819, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_48 :
    ltS1rem1_boxOk 2 ⟨819, 823, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_49 :
    ltS1rem1_boxOk 2 ⟨823, 827, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_50 :
    ltS1rem1_boxOk 2 ⟨827, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_51 :
    ltS1rem1_boxOk 2 ⟨831, 835, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_52 :
    ltS1rem1_boxOk 2 ⟨835, 839, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_53 :
    ltS1rem1_boxOk 2 ⟨839, 843, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_54 :
    ltS1rem1_boxOk 2 ⟨843, 851, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_55 :
    ltS1rem1_boxOk 2 ⟨851, 859, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_56 :
    ltS1rem1_boxOk 2 ⟨859, 867, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_57 :
    ltS1rem1_boxOk 2 ⟨867, 875, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_58 :
    ltS1rem1_boxOk 2 ⟨875, 883, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_59 :
    ltS1rem1_boxOk 2 ⟨883, 891, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_60 :
    ltS1rem1_boxOk 2 ⟨891, 899, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_61 :
    ltS1rem1_boxOk 2 ⟨899, 907, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_62 :
    ltS1rem1_boxOk 2 ⟨907, 915, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_63 :
    ltS1rem1_boxOk 2 ⟨915, 923, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_64 :
    ltS1rem1_boxOk 2 ⟨923, 931, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_65 :
    ltS1rem1_boxOk 2 ⟨931, 947, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_66 :
    ltS1rem1_boxOk 2 ⟨947, 963, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_67 :
    ltS1rem1_boxOk 2 ⟨963, 979, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_68 :
    ltS1rem1_boxOk 2 ⟨979, 995, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_69 :
    ltS1rem1_boxOk 2 ⟨995, 1011, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_70 :
    ltS1rem1_boxOk 2 ⟨1011, 1027, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_71 :
    ltS1rem1_boxOk 2 ⟨1027, 1043, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_72 :
    ltS1rem1_boxOk 2 ⟨1043, 1059, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_73 :
    ltS1rem1_boxOk 2 ⟨1059, 1075, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_74 :
    ltS1rem1_boxOk 2 ⟨1075, 1091, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_75 :
    ltS1rem1_boxOk 2 ⟨1091, 1107, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_76 :
    ltS1rem1_boxOk 2 ⟨1107, 1123, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_77 :
    ltS1rem1_boxOk 2 ⟨1123, 1139, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_78 :
    ltS1rem1_boxOk 2 ⟨1139, 1155, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_79 :
    ltS1rem1_boxOk 2 ⟨1155, 1171, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_80 :
    ltS1rem1_boxOk 2 ⟨1171, 1203, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_81 :
    ltS1rem1_boxOk 2 ⟨1203, 1235, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_82 :
    ltS1rem1_boxOk 2 ⟨1235, 1267, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_83 :
    ltS1rem1_boxOk 2 ⟨1267, 1299, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_84 :
    ltS1rem1_boxOk 2 ⟨1299, 1331, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_85 :
    ltS1rem1_boxOk 2 ⟨1331, 1363, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_86 :
    ltS1rem1_boxOk 2 ⟨1363, 1395, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_87 :
    ltS1rem1_boxOk 2 ⟨1395, 1427, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_88 :
    ltS1rem1_boxOk 2 ⟨1427, 1459, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_89 :
    ltS1rem1_boxOk 2 ⟨1459, 1491, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_90 :
    ltS1rem1_boxOk 2 ⟨1491, 1523, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_91 :
    ltS1rem1_boxOk 2 ⟨1523, 1555, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_92 :
    ltS1rem1_boxOk 2 ⟨1555, 1587, 128, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_93 :
    ltS1rem1_boxOk 2 ⟨1587, 1619, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_94 :
    ltS1rem1_boxOk 2 ⟨1619, 1651, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_95 :
    ltS1rem1_boxOk 2 ⟨1651, 1683, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_96 :
    ltS1rem1_boxOk 2 ⟨1683, 1747, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_97 :
    ltS1rem1_boxOk 2 ⟨1747, 1811, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_98 :
    ltS1rem1_boxOk 2 ⟨1811, 1875, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_99 :
    ltS1rem1_boxOk 2 ⟨1875, 1939, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_100 :
    ltS1rem1_boxOk 2 ⟨1939, 2003, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_101 :
    ltS1rem1_boxOk 2 ⟨2003, 2067, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_102 :
    ltS1rem1_boxOk 2 ⟨2067, 2131, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_103 :
    ltS1rem1_boxOk 2 ⟨2131, 2195, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_104 :
    ltS1rem1_boxOk 2 ⟨2195, 2259, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_105 :
    ltS1rem1_boxOk 2 ⟨2259, 2323, 128, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_106 :
    ltS1rem1_boxOk 2 ⟨2323, 2387, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_107 :
    ltS1rem1_boxOk 2 ⟨2387, 2451, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_108 :
    ltS1rem1_boxOk 2 ⟨2451, 2515, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_109 :
    ltS1rem1_boxOk 2 ⟨2515, 2643, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_110 :
    ltS1rem1_boxOk 2 ⟨2643, 2771, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_111 :
    ltS1rem1_boxOk 2 ⟨2771, 2899, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_112 :
    ltS1rem1_boxOk 2 ⟨2899, 3027, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_113 :
    ltS1rem1_boxOk 2 ⟨3027, 3155, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_114 :
    ltS1rem1_boxOk 2 ⟨3155, 3283, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_115 :
    ltS1rem1_boxOk 2 ⟨3283, 3411, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_116 :
    ltS1rem1_boxOk 2 ⟨3411, 3539, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_117 :
    ltS1rem1_boxOk 2 ⟨3539, 3667, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_118 :
    ltS1rem1_boxOk 2 ⟨3667, 3795, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_119 :
    ltS1rem1_boxOk 2 ⟨3795, 4051, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_120 :
    ltS1rem1_boxOk 2 ⟨4051, 4307, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_121 :
    ltS1rem1_boxOk 2 ⟨4307, 4563, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_122 :
    ltS1rem1_boxOk 2 ⟨4563, 4819, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_123 :
    ltS1rem1_boxOk 2 ⟨4819, 5075, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_124 :
    ltS1rem1_boxOk 2 ⟨5075, 5331, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_125 :
    ltS1rem1_boxOk 2 ⟨5331, 5587, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_126 :
    ltS1rem1_boxOk 2 ⟨5587, 5843, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_127 :
    ltS1rem1_boxOk 2 ⟨5843, 6099, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_128 :
    ltS1rem1_boxOk 2 ⟨6099, 6355, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_129 :
    ltS1rem1_boxOk 2 ⟨6355, 6867, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_130 :
    ltS1rem1_boxOk 2 ⟨13734, 14547, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_131 :
    ltS1rem1_boxOk 2 ⟨14547, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      2 60 1
      891 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      2 60 1
      3 1 (ltS1rem1_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_59 <|
  hr
private theorem ltS1rem1_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      2 60 1
      4051 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      2 60 1
      891 128 (ltS1rem1_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_119 <|
  hr
private theorem ltS1rem1_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      2 60 1
      4051 128 ltS1rem1_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp2_131 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem1_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      2 60 1
      3 1 ltS1rem1_sp2_boxes = true :=
  ltS1rem1_sp2_ok_s0 <|
  ltS1rem1_sp2_ok_s1 <|
  ltS1rem1_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
