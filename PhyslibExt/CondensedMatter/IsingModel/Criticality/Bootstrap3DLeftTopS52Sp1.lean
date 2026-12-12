/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS52Core

/-!
# Single Spin Chunk 1 for `[0.5130, 0.5135] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS52` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS52_sp4_0 :
    ltS52_boxOk 4 ⟨1280, 1281, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_1 :
    ltS52_boxOk 4 ⟨1281, 1282, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_2 :
    ltS52_boxOk 4 ⟨1282, 1283, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_3 :
    ltS52_boxOk 4 ⟨1283, 1284, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_4 :
    ltS52_boxOk 4 ⟨1284, 1285, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_5 :
    ltS52_boxOk 4 ⟨1285, 1286, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_6 :
    ltS52_boxOk 4 ⟨1286, 1287, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_7 :
    ltS52_boxOk 4 ⟨1287, 1288, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_8 :
    ltS52_boxOk 4 ⟨1288, 1289, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_9 :
    ltS52_boxOk 4 ⟨1289, 1290, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_10 :
    ltS52_boxOk 4 ⟨1290, 1291, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_11 :
    ltS52_boxOk 4 ⟨1291, 1292, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_12 :
    ltS52_boxOk 4 ⟨1292, 1293, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_13 :
    ltS52_boxOk 4 ⟨1293, 1294, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_14 :
    ltS52_boxOk 4 ⟨1294, 1295, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_15 :
    ltS52_boxOk 4 ⟨1295, 1296, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_16 :
    ltS52_boxOk 4 ⟨1296, 1297, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_17 :
    ltS52_boxOk 4 ⟨1297, 1298, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_18 :
    ltS52_boxOk 4 ⟨1298, 1299, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_19 :
    ltS52_boxOk 4 ⟨1299, 1300, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_20 :
    ltS52_boxOk 4 ⟨1300, 1301, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_21 :
    ltS52_boxOk 4 ⟨1301, 1302, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_22 :
    ltS52_boxOk 4 ⟨1302, 1303, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_23 :
    ltS52_boxOk 4 ⟨1303, 1304, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_24 :
    ltS52_boxOk 4 ⟨1304, 1305, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_25 :
    ltS52_boxOk 4 ⟨1305, 1306, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_26 :
    ltS52_boxOk 4 ⟨1306, 1307, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_27 :
    ltS52_boxOk 4 ⟨1307, 1308, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_28 :
    ltS52_boxOk 4 ⟨1308, 1309, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_29 :
    ltS52_boxOk 4 ⟨1309, 1310, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_30 :
    ltS52_boxOk 4 ⟨1310, 1311, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_31 :
    ltS52_boxOk 4 ⟨1311, 1312, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_32 :
    ltS52_boxOk 4 ⟨1312, 1313, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_33 :
    ltS52_boxOk 4 ⟨1313, 1314, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_34 :
    ltS52_boxOk 4 ⟨1314, 1315, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_35 :
    ltS52_boxOk 4 ⟨1315, 1316, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_36 :
    ltS52_boxOk 4 ⟨1316, 1317, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_37 :
    ltS52_boxOk 4 ⟨1317, 1318, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_38 :
    ltS52_boxOk 4 ⟨1318, 1319, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_39 :
    ltS52_boxOk 4 ⟨1319, 1320, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_40 :
    ltS52_boxOk 4 ⟨1320, 1321, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_41 :
    ltS52_boxOk 4 ⟨1321, 1322, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_42 :
    ltS52_boxOk 4 ⟨1322, 1323, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_43 :
    ltS52_boxOk 4 ⟨1323, 1324, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_44 :
    ltS52_boxOk 4 ⟨1324, 1325, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_45 :
    ltS52_boxOk 4 ⟨1325, 1326, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_46 :
    ltS52_boxOk 4 ⟨1326, 1327, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_47 :
    ltS52_boxOk 4 ⟨1327, 1328, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_48 :
    ltS52_boxOk 4 ⟨1328, 1329, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_49 :
    ltS52_boxOk 4 ⟨1329, 1330, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_50 :
    ltS52_boxOk 4 ⟨1330, 1331, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_51 :
    ltS52_boxOk 4 ⟨1331, 1332, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_52 :
    ltS52_boxOk 4 ⟨1332, 1333, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_53 :
    ltS52_boxOk 4 ⟨1333, 1334, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_54 :
    ltS52_boxOk 4 ⟨1334, 1335, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_55 :
    ltS52_boxOk 4 ⟨1335, 1336, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_56 :
    ltS52_boxOk 4 ⟨1336, 1337, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_57 :
    ltS52_boxOk 4 ⟨1337, 1338, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_58 :
    ltS52_boxOk 4 ⟨1338, 1339, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_59 :
    ltS52_boxOk 4 ⟨1339, 1340, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_60 :
    ltS52_boxOk 4 ⟨670, 671, 128, 28, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_61 :
    ltS52_boxOk 4 ⟨671, 672, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_62 :
    ltS52_boxOk 4 ⟨672, 673, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_63 :
    ltS52_boxOk 4 ⟨673, 674, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_64 :
    ltS52_boxOk 4 ⟨674, 675, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_65 :
    ltS52_boxOk 4 ⟨675, 676, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_66 :
    ltS52_boxOk 4 ⟨676, 677, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_67 :
    ltS52_boxOk 4 ⟨677, 678, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_68 :
    ltS52_boxOk 4 ⟨678, 679, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_69 :
    ltS52_boxOk 4 ⟨679, 680, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_70 :
    ltS52_boxOk 4 ⟨680, 681, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_71 :
    ltS52_boxOk 4 ⟨681, 682, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_72 :
    ltS52_boxOk 4 ⟨682, 683, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_73 :
    ltS52_boxOk 4 ⟨683, 684, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_74 :
    ltS52_boxOk 4 ⟨684, 685, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_75 :
    ltS52_boxOk 4 ⟨685, 686, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_76 :
    ltS52_boxOk 4 ⟨686, 687, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_77 :
    ltS52_boxOk 4 ⟨687, 688, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_78 :
    ltS52_boxOk 4 ⟨688, 689, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_79 :
    ltS52_boxOk 4 ⟨689, 690, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_80 :
    ltS52_boxOk 4 ⟨690, 691, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_81 :
    ltS52_boxOk 4 ⟨691, 692, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_82 :
    ltS52_boxOk 4 ⟨692, 693, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_83 :
    ltS52_boxOk 4 ⟨693, 694, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_84 :
    ltS52_boxOk 4 ⟨694, 695, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_85 :
    ltS52_boxOk 4 ⟨695, 696, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_86 :
    ltS52_boxOk 4 ⟨696, 697, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_87 :
    ltS52_boxOk 4 ⟨697, 698, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_88 :
    ltS52_boxOk 4 ⟨698, 699, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_89 :
    ltS52_boxOk 4 ⟨699, 700, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_90 :
    ltS52_boxOk 4 ⟨700, 701, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_91 :
    ltS52_boxOk 4 ⟨701, 702, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_92 :
    ltS52_boxOk 4 ⟨702, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_93 :
    ltS52_boxOk 4 ⟨703, 704, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_94 :
    ltS52_boxOk 4 ⟨704, 705, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_95 :
    ltS52_boxOk 4 ⟨705, 706, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_96 :
    ltS52_boxOk 4 ⟨706, 707, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_97 :
    ltS52_boxOk 4 ⟨707, 708, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_98 :
    ltS52_boxOk 4 ⟨708, 709, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_99 :
    ltS52_boxOk 4 ⟨709, 710, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_100 :
    ltS52_boxOk 4 ⟨710, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_101 :
    ltS52_boxOk 4 ⟨711, 712, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_102 :
    ltS52_boxOk 4 ⟨712, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_103 :
    ltS52_boxOk 4 ⟨713, 714, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_104 :
    ltS52_boxOk 4 ⟨714, 715, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_105 :
    ltS52_boxOk 4 ⟨715, 716, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_106 :
    ltS52_boxOk 4 ⟨716, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_107 :
    ltS52_boxOk 4 ⟨717, 718, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_108 :
    ltS52_boxOk 4 ⟨718, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_109 :
    ltS52_boxOk 4 ⟨719, 720, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_110 :
    ltS52_boxOk 4 ⟨720, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_111 :
    ltS52_boxOk 4 ⟨721, 722, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_112 :
    ltS52_boxOk 4 ⟨722, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_113 :
    ltS52_boxOk 4 ⟨723, 724, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_114 :
    ltS52_boxOk 4 ⟨724, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_115 :
    ltS52_boxOk 4 ⟨725, 726, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_116 :
    ltS52_boxOk 4 ⟨726, 727, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_117 :
    ltS52_boxOk 4 ⟨727, 728, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_118 :
    ltS52_boxOk 4 ⟨728, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_119 :
    ltS52_boxOk 4 ⟨729, 730, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_120 :
    ltS52_boxOk 4 ⟨730, 731, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_121 :
    ltS52_boxOk 4 ⟨731, 732, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_122 :
    ltS52_boxOk 4 ⟨732, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_123 :
    ltS52_boxOk 4 ⟨733, 734, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_124 :
    ltS52_boxOk 4 ⟨734, 735, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_125 :
    ltS52_boxOk 4 ⟨735, 736, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_126 :
    ltS52_boxOk 4 ⟨736, 737, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_127 :
    ltS52_boxOk 4 ⟨737, 738, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_128 :
    ltS52_boxOk 4 ⟨738, 739, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_129 :
    ltS52_boxOk 4 ⟨739, 740, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_130 :
    ltS52_boxOk 4 ⟨740, 741, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_131 :
    ltS52_boxOk 4 ⟨741, 742, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_132 :
    ltS52_boxOk 4 ⟨742, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_133 :
    ltS52_boxOk 4 ⟨743, 744, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_134 :
    ltS52_boxOk 4 ⟨744, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_135 :
    ltS52_boxOk 4 ⟨745, 746, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_136 :
    ltS52_boxOk 4 ⟨373, 374, 64, 28, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_137 :
    ltS52_boxOk 4 ⟨374, 375, 64, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_138 :
    ltS52_boxOk 4 ⟨375, 376, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_139 :
    ltS52_boxOk 4 ⟨376, 377, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_140 :
    ltS52_boxOk 4 ⟨377, 378, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_141 :
    ltS52_boxOk 4 ⟨378, 379, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_142 :
    ltS52_boxOk 4 ⟨379, 380, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_143 :
    ltS52_boxOk 4 ⟨380, 381, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_144 :
    ltS52_boxOk 4 ⟨381, 382, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_145 :
    ltS52_boxOk 4 ⟨382, 383, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_146 :
    ltS52_boxOk 4 ⟨383, 384, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_147 :
    ltS52_boxOk 4 ⟨384, 385, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_148 :
    ltS52_boxOk 4 ⟨385, 386, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_149 :
    ltS52_boxOk 4 ⟨386, 387, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_150 :
    ltS52_boxOk 4 ⟨387, 388, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_151 :
    ltS52_boxOk 4 ⟨388, 389, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_152 :
    ltS52_boxOk 4 ⟨389, 390, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_153 :
    ltS52_boxOk 4 ⟨390, 391, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_154 :
    ltS52_boxOk 4 ⟨391, 392, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_155 :
    ltS52_boxOk 4 ⟨392, 393, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_156 :
    ltS52_boxOk 4 ⟨393, 394, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_157 :
    ltS52_boxOk 4 ⟨394, 395, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_158 :
    ltS52_boxOk 4 ⟨395, 396, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_159 :
    ltS52_boxOk 4 ⟨396, 397, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_160 :
    ltS52_boxOk 4 ⟨397, 398, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_161 :
    ltS52_boxOk 4 ⟨398, 399, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_162 :
    ltS52_boxOk 4 ⟨399, 400, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_163 :
    ltS52_boxOk 4 ⟨400, 401, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_164 :
    ltS52_boxOk 4 ⟨401, 402, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_165 :
    ltS52_boxOk 4 ⟨402, 403, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_166 :
    ltS52_boxOk 4 ⟨403, 404, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_167 :
    ltS52_boxOk 4 ⟨404, 405, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_168 :
    ltS52_boxOk 4 ⟨405, 406, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_169 :
    ltS52_boxOk 4 ⟨406, 407, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_170 :
    ltS52_boxOk 4 ⟨407, 408, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_171 :
    ltS52_boxOk 4 ⟨408, 409, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_172 :
    ltS52_boxOk 4 ⟨409, 410, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_173 :
    ltS52_boxOk 4 ⟨410, 411, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_174 :
    ltS52_boxOk 4 ⟨411, 412, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_175 :
    ltS52_boxOk 4 ⟨412, 413, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_176 :
    ltS52_boxOk 4 ⟨413, 414, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_177 :
    ltS52_boxOk 4 ⟨414, 415, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_178 :
    ltS52_boxOk 4 ⟨415, 416, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_179 :
    ltS52_boxOk 4 ⟨416, 417, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_180 :
    ltS52_boxOk 4 ⟨417, 418, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_181 :
    ltS52_boxOk 4 ⟨418, 419, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_182 :
    ltS52_boxOk 4 ⟨419, 420, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_183 :
    ltS52_boxOk 4 ⟨420, 421, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_184 :
    ltS52_boxOk 4 ⟨421, 422, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_185 :
    ltS52_boxOk 4 ⟨422, 423, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_186 :
    ltS52_boxOk 4 ⟨423, 424, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_187 :
    ltS52_boxOk 4 ⟨424, 425, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_188 :
    ltS52_boxOk 4 ⟨425, 426, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_189 :
    ltS52_boxOk 4 ⟨426, 427, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_190 :
    ltS52_boxOk 4 ⟨427, 428, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_191 :
    ltS52_boxOk 4 ⟨428, 429, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_192 :
    ltS52_boxOk 4 ⟨429, 430, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_193 :
    ltS52_boxOk 4 ⟨430, 431, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_194 :
    ltS52_boxOk 4 ⟨431, 432, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_195 :
    ltS52_boxOk 4 ⟨432, 433, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_196 :
    ltS52_boxOk 4 ⟨433, 434, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_197 :
    ltS52_boxOk 4 ⟨434, 435, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_198 :
    ltS52_boxOk 4 ⟨435, 436, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_199 :
    ltS52_boxOk 4 ⟨436, 437, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_200 :
    ltS52_boxOk 4 ⟨437, 438, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_201 :
    ltS52_boxOk 4 ⟨438, 439, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_202 :
    ltS52_boxOk 4 ⟨439, 440, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_203 :
    ltS52_boxOk 4 ⟨440, 441, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_204 :
    ltS52_boxOk 4 ⟨441, 442, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_205 :
    ltS52_boxOk 4 ⟨442, 443, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_206 :
    ltS52_boxOk 4 ⟨443, 444, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_207 :
    ltS52_boxOk 4 ⟨444, 445, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_208 :
    ltS52_boxOk 4 ⟨445, 446, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_209 :
    ltS52_boxOk 4 ⟨446, 447, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_210 :
    ltS52_boxOk 4 ⟨447, 448, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_211 :
    ltS52_boxOk 4 ⟨448, 449, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_212 :
    ltS52_boxOk 4 ⟨449, 450, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_213 :
    ltS52_boxOk 4 ⟨450, 451, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_214 :
    ltS52_boxOk 4 ⟨451, 452, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_215 :
    ltS52_boxOk 4 ⟨452, 453, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_216 :
    ltS52_boxOk 4 ⟨453, 454, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_217 :
    ltS52_boxOk 4 ⟨454, 455, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_218 :
    ltS52_boxOk 4 ⟨455, 456, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_219 :
    ltS52_boxOk 4 ⟨456, 457, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_220 :
    ltS52_boxOk 4 ⟨457, 458, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_221 :
    ltS52_boxOk 4 ⟨458, 459, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_222 :
    ltS52_boxOk 4 ⟨459, 460, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_223 :
    ltS52_boxOk 4 ⟨460, 461, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_224 :
    ltS52_boxOk 4 ⟨461, 462, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_225 :
    ltS52_boxOk 4 ⟨462, 463, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_226 :
    ltS52_boxOk 4 ⟨463, 464, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_227 :
    ltS52_boxOk 4 ⟨464, 465, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_228 :
    ltS52_boxOk 4 ⟨465, 466, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_229 :
    ltS52_boxOk 4 ⟨466, 467, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_230 :
    ltS52_boxOk 4 ⟨467, 468, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_231 :
    ltS52_boxOk 4 ⟨468, 469, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_232 :
    ltS52_boxOk 4 ⟨469, 470, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_233 :
    ltS52_boxOk 4 ⟨470, 471, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_234 :
    ltS52_boxOk 4 ⟨471, 472, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_235 :
    ltS52_boxOk 4 ⟨472, 473, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_236 :
    ltS52_boxOk 4 ⟨473, 474, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_237 :
    ltS52_boxOk 4 ⟨474, 475, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_238 :
    ltS52_boxOk 4 ⟨475, 476, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_239 :
    ltS52_boxOk 4 ⟨476, 477, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_240 :
    ltS52_boxOk 4 ⟨477, 478, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_241 :
    ltS52_boxOk 4 ⟨478, 479, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_242 :
    ltS52_boxOk 4 ⟨479, 480, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_243 :
    ltS52_boxOk 4 ⟨480, 481, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_244 :
    ltS52_boxOk 4 ⟨481, 482, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_245 :
    ltS52_boxOk 4 ⟨482, 483, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_246 :
    ltS52_boxOk 4 ⟨483, 484, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_247 :
    ltS52_boxOk 4 ⟨484, 485, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_248 :
    ltS52_boxOk 4 ⟨485, 486, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_249 :
    ltS52_boxOk 4 ⟨486, 487, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_250 :
    ltS52_boxOk 4 ⟨487, 488, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_251 :
    ltS52_boxOk 4 ⟨488, 489, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_252 :
    ltS52_boxOk 4 ⟨489, 490, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_253 :
    ltS52_boxOk 4 ⟨490, 491, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_254 :
    ltS52_boxOk 4 ⟨491, 492, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_255 :
    ltS52_boxOk 4 ⟨492, 493, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_256 :
    ltS52_boxOk 4 ⟨493, 494, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_257 :
    ltS52_boxOk 4 ⟨494, 495, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_258 :
    ltS52_boxOk 4 ⟨495, 497, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_259 :
    ltS52_boxOk 4 ⟨497, 499, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_260 :
    ltS52_boxOk 4 ⟨499, 501, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_261 :
    ltS52_boxOk 4 ⟨501, 503, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_262 :
    ltS52_boxOk 4 ⟨503, 505, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_263 :
    ltS52_boxOk 4 ⟨505, 507, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_264 :
    ltS52_boxOk 4 ⟨507, 509, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_265 :
    ltS52_boxOk 4 ⟨509, 511, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_266 :
    ltS52_boxOk 4 ⟨511, 513, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_267 :
    ltS52_boxOk 4 ⟨513, 515, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_268 :
    ltS52_boxOk 4 ⟨515, 517, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_269 :
    ltS52_boxOk 4 ⟨517, 519, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_270 :
    ltS52_boxOk 4 ⟨519, 521, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_271 :
    ltS52_boxOk 4 ⟨521, 523, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_272 :
    ltS52_boxOk 4 ⟨523, 525, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_273 :
    ltS52_boxOk 4 ⟨525, 527, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_274 :
    ltS52_boxOk 4 ⟨527, 529, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_275 :
    ltS52_boxOk 4 ⟨529, 531, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_276 :
    ltS52_boxOk 4 ⟨531, 533, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_277 :
    ltS52_boxOk 4 ⟨533, 535, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_278 :
    ltS52_boxOk 4 ⟨535, 537, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_279 :
    ltS52_boxOk 4 ⟨537, 539, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_280 :
    ltS52_boxOk 4 ⟨539, 541, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_281 :
    ltS52_boxOk 4 ⟨541, 543, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_282 :
    ltS52_boxOk 4 ⟨543, 545, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_283 :
    ltS52_boxOk 4 ⟨545, 549, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_284 :
    ltS52_boxOk 4 ⟨549, 553, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_285 :
    ltS52_boxOk 4 ⟨553, 557, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_286 :
    ltS52_boxOk 4 ⟨557, 561, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_287 :
    ltS52_boxOk 4 ⟨561, 565, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_288 :
    ltS52_boxOk 4 ⟨565, 569, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_289 :
    ltS52_boxOk 4 ⟨569, 573, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_290 :
    ltS52_boxOk 4 ⟨573, 577, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_291 :
    ltS52_boxOk 4 ⟨577, 581, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_292 :
    ltS52_boxOk 4 ⟨581, 585, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_293 :
    ltS52_boxOk 4 ⟨585, 589, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_294 :
    ltS52_boxOk 4 ⟨589, 593, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_295 :
    ltS52_boxOk 4 ⟨593, 597, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_296 :
    ltS52_boxOk 4 ⟨597, 601, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_297 :
    ltS52_boxOk 4 ⟨601, 605, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_298 :
    ltS52_boxOk 4 ⟨605, 609, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_299 :
    ltS52_boxOk 4 ⟨609, 613, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_300 :
    ltS52_boxOk 4 ⟨613, 617, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_301 :
    ltS52_boxOk 4 ⟨617, 621, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_302 :
    ltS52_boxOk 4 ⟨621, 625, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_303 :
    ltS52_boxOk 4 ⟨625, 633, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_304 :
    ltS52_boxOk 4 ⟨633, 641, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_305 :
    ltS52_boxOk 4 ⟨641, 649, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_306 :
    ltS52_boxOk 4 ⟨649, 657, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_307 :
    ltS52_boxOk 4 ⟨657, 665, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_308 :
    ltS52_boxOk 4 ⟨665, 673, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_309 :
    ltS52_boxOk 4 ⟨673, 681, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_310 :
    ltS52_boxOk 4 ⟨681, 689, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_311 :
    ltS52_boxOk 4 ⟨689, 697, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_312 :
    ltS52_boxOk 4 ⟨697, 705, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_313 :
    ltS52_boxOk 4 ⟨705, 713, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_314 :
    ltS52_boxOk 4 ⟨713, 721, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_315 :
    ltS52_boxOk 4 ⟨721, 729, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_316 :
    ltS52_boxOk 4 ⟨729, 737, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_317 :
    ltS52_boxOk 4 ⟨737, 745, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_318 :
    ltS52_boxOk 4 ⟨745, 753, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_319 :
    ltS52_boxOk 4 ⟨753, 761, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_320 :
    ltS52_boxOk 4 ⟨761, 777, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_321 :
    ltS52_boxOk 4 ⟨777, 793, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_322 :
    ltS52_boxOk 4 ⟨793, 809, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_323 :
    ltS52_boxOk 4 ⟨809, 825, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_324 :
    ltS52_boxOk 4 ⟨825, 841, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_325 :
    ltS52_boxOk 4 ⟨841, 857, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_326 :
    ltS52_boxOk 4 ⟨857, 873, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_327 :
    ltS52_boxOk 4 ⟨873, 889, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_328 :
    ltS52_boxOk 4 ⟨889, 905, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_329 :
    ltS52_boxOk 4 ⟨905, 921, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_330 :
    ltS52_boxOk 4 ⟨921, 937, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_331 :
    ltS52_boxOk 4 ⟨937, 953, 64, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_332 :
    ltS52_boxOk 4 ⟨953, 969, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_333 :
    ltS52_boxOk 4 ⟨969, 985, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_334 :
    ltS52_boxOk 4 ⟨985, 1017, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_335 :
    ltS52_boxOk 4 ⟨1017, 1049, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_336 :
    ltS52_boxOk 4 ⟨1049, 1081, 64, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_337 :
    ltS52_boxOk 4 ⟨1081, 1113, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_338 :
    ltS52_boxOk 4 ⟨1113, 1145, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_339 :
    ltS52_boxOk 4 ⟨1145, 1177, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_340 :
    ltS52_boxOk 4 ⟨1177, 1209, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_341 :
    ltS52_boxOk 4 ⟨1209, 1241, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_342 :
    ltS52_boxOk 4 ⟨1241, 1273, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_343 :
    ltS52_boxOk 4 ⟨1273, 1305, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_344 :
    ltS52_boxOk 4 ⟨1305, 1337, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_345 :
    ltS52_boxOk 4 ⟨1337, 1369, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_346 :
    ltS52_boxOk 4 ⟨1369, 1401, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_347 :
    ltS52_boxOk 4 ⟨1401, 1465, 64, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_348 :
    ltS52_boxOk 4 ⟨1465, 1529, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_349 :
    ltS52_boxOk 4 ⟨1529, 1593, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_350 :
    ltS52_boxOk 4 ⟨1593, 1657, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_351 :
    ltS52_boxOk 4 ⟨1657, 1721, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_352 :
    ltS52_boxOk 4 ⟨1721, 1785, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_353 :
    ltS52_boxOk 4 ⟨1785, 1849, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_354 :
    ltS52_boxOk 4 ⟨1849, 1913, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_355 :
    ltS52_boxOk 4 ⟨1913, 1977, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_356 :
    ltS52_boxOk 4 ⟨1977, 2041, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_357 :
    ltS52_boxOk 4 ⟨2041, 2105, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_358 :
    ltS52_boxOk 4 ⟨2105, 2233, 64, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_359 :
    ltS52_boxOk 4 ⟨2233, 2361, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_360 :
    ltS52_boxOk 4 ⟨2361, 2489, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_361 :
    ltS52_boxOk 4 ⟨2489, 2617, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_362 :
    ltS52_boxOk 4 ⟨2617, 2745, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_363 :
    ltS52_boxOk 4 ⟨2745, 2873, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_364 :
    ltS52_boxOk 4 ⟨2873, 3001, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_365 :
    ltS52_boxOk 4 ⟨3001, 3129, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_366 :
    ltS52_boxOk 4 ⟨3129, 3257, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_367 :
    ltS52_boxOk 4 ⟨3257, 3385, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_368 :
    ltS52_boxOk 4 ⟨3385, 3513, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_369 :
    ltS52_boxOk 4 ⟨3513, 3769, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_370 :
    ltS52_boxOk 4 ⟨3769, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      1340 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      5 1 (ltS52_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_59 <|
  hr
private theorem ltS52_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      730 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      1340 256 (ltS52_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_119 <|
  hr
private theorem ltS52_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      417 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      730 128 (ltS52_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_179 <|
  hr
private theorem ltS52_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      477 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      417 64 (ltS52_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_239 <|
  hr
private theorem ltS52_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      613 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      477 64 (ltS52_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_299 <|
  hr
private theorem ltS52_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      2361 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      613 64 (ltS52_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_359 <|
  hr
private theorem ltS52_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      2361 64 ltS52_sp4_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp4_370 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS52_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      4 60 1
      5 1 ltS52_sp4_boxes = true :=
  ltS52_sp4_ok_s0 <|
  ltS52_sp4_ok_s1 <|
  ltS52_sp4_ok_s2 <|
  ltS52_sp4_ok_s3 <|
  ltS52_sp4_ok_s4 <|
  ltS52_sp4_ok_s5 <|
  ltS52_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
