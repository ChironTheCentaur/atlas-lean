/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS55Core

/-!
# Single Spin Chunk 1 for `[0.51450, 0.51485] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS55` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS55_sp4_0 :
    ltS55_boxOk 4 ⟨1280, 1281, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_1 :
    ltS55_boxOk 4 ⟨1281, 1282, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_2 :
    ltS55_boxOk 4 ⟨1282, 1283, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_3 :
    ltS55_boxOk 4 ⟨1283, 1284, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_4 :
    ltS55_boxOk 4 ⟨1284, 1285, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_5 :
    ltS55_boxOk 4 ⟨1285, 1286, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_6 :
    ltS55_boxOk 4 ⟨1286, 1287, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_7 :
    ltS55_boxOk 4 ⟨1287, 1288, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_8 :
    ltS55_boxOk 4 ⟨1288, 1289, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_9 :
    ltS55_boxOk 4 ⟨1289, 1290, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_10 :
    ltS55_boxOk 4 ⟨1290, 1291, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_11 :
    ltS55_boxOk 4 ⟨1291, 1292, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_12 :
    ltS55_boxOk 4 ⟨1292, 1293, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_13 :
    ltS55_boxOk 4 ⟨1293, 1294, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_14 :
    ltS55_boxOk 4 ⟨1294, 1295, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_15 :
    ltS55_boxOk 4 ⟨1295, 1296, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_16 :
    ltS55_boxOk 4 ⟨1296, 1297, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_17 :
    ltS55_boxOk 4 ⟨1297, 1298, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_18 :
    ltS55_boxOk 4 ⟨1298, 1299, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_19 :
    ltS55_boxOk 4 ⟨1299, 1300, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_20 :
    ltS55_boxOk 4 ⟨1300, 1301, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_21 :
    ltS55_boxOk 4 ⟨1301, 1302, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_22 :
    ltS55_boxOk 4 ⟨1302, 1303, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_23 :
    ltS55_boxOk 4 ⟨1303, 1304, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_24 :
    ltS55_boxOk 4 ⟨1304, 1305, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_25 :
    ltS55_boxOk 4 ⟨1305, 1306, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_26 :
    ltS55_boxOk 4 ⟨1306, 1307, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_27 :
    ltS55_boxOk 4 ⟨1307, 1308, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_28 :
    ltS55_boxOk 4 ⟨1308, 1309, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_29 :
    ltS55_boxOk 4 ⟨1309, 1310, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_30 :
    ltS55_boxOk 4 ⟨1310, 1311, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_31 :
    ltS55_boxOk 4 ⟨1311, 1312, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_32 :
    ltS55_boxOk 4 ⟨1312, 1313, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_33 :
    ltS55_boxOk 4 ⟨1313, 1314, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_34 :
    ltS55_boxOk 4 ⟨1314, 1315, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_35 :
    ltS55_boxOk 4 ⟨1315, 1316, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_36 :
    ltS55_boxOk 4 ⟨1316, 1317, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_37 :
    ltS55_boxOk 4 ⟨1317, 1318, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_38 :
    ltS55_boxOk 4 ⟨1318, 1319, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_39 :
    ltS55_boxOk 4 ⟨1319, 1320, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_40 :
    ltS55_boxOk 4 ⟨1320, 1321, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_41 :
    ltS55_boxOk 4 ⟨1321, 1322, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_42 :
    ltS55_boxOk 4 ⟨1322, 1323, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_43 :
    ltS55_boxOk 4 ⟨1323, 1324, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_44 :
    ltS55_boxOk 4 ⟨1324, 1325, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_45 :
    ltS55_boxOk 4 ⟨1325, 1326, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_46 :
    ltS55_boxOk 4 ⟨1326, 1327, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_47 :
    ltS55_boxOk 4 ⟨1327, 1328, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_48 :
    ltS55_boxOk 4 ⟨1328, 1329, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_49 :
    ltS55_boxOk 4 ⟨1329, 1330, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_50 :
    ltS55_boxOk 4 ⟨1330, 1331, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_51 :
    ltS55_boxOk 4 ⟨1331, 1332, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_52 :
    ltS55_boxOk 4 ⟨1332, 1333, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_53 :
    ltS55_boxOk 4 ⟨1333, 1334, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_54 :
    ltS55_boxOk 4 ⟨1334, 1335, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_55 :
    ltS55_boxOk 4 ⟨1335, 1336, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_56 :
    ltS55_boxOk 4 ⟨1336, 1337, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_57 :
    ltS55_boxOk 4 ⟨1337, 1338, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_58 :
    ltS55_boxOk 4 ⟨1338, 1339, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_59 :
    ltS55_boxOk 4 ⟨1339, 1340, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_60 :
    ltS55_boxOk 4 ⟨1340, 1341, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_61 :
    ltS55_boxOk 4 ⟨1341, 1342, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_62 :
    ltS55_boxOk 4 ⟨671, 672, 128, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_63 :
    ltS55_boxOk 4 ⟨672, 673, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_64 :
    ltS55_boxOk 4 ⟨673, 674, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_65 :
    ltS55_boxOk 4 ⟨674, 675, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_66 :
    ltS55_boxOk 4 ⟨675, 676, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_67 :
    ltS55_boxOk 4 ⟨676, 677, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_68 :
    ltS55_boxOk 4 ⟨677, 678, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_69 :
    ltS55_boxOk 4 ⟨678, 679, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_70 :
    ltS55_boxOk 4 ⟨679, 680, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_71 :
    ltS55_boxOk 4 ⟨680, 681, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_72 :
    ltS55_boxOk 4 ⟨681, 682, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_73 :
    ltS55_boxOk 4 ⟨682, 683, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_74 :
    ltS55_boxOk 4 ⟨683, 684, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_75 :
    ltS55_boxOk 4 ⟨684, 685, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_76 :
    ltS55_boxOk 4 ⟨685, 686, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_77 :
    ltS55_boxOk 4 ⟨686, 687, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_78 :
    ltS55_boxOk 4 ⟨687, 688, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_79 :
    ltS55_boxOk 4 ⟨688, 689, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_80 :
    ltS55_boxOk 4 ⟨689, 690, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_81 :
    ltS55_boxOk 4 ⟨690, 691, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_82 :
    ltS55_boxOk 4 ⟨691, 692, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_83 :
    ltS55_boxOk 4 ⟨692, 693, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_84 :
    ltS55_boxOk 4 ⟨693, 694, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_85 :
    ltS55_boxOk 4 ⟨694, 695, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_86 :
    ltS55_boxOk 4 ⟨695, 696, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_87 :
    ltS55_boxOk 4 ⟨696, 697, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_88 :
    ltS55_boxOk 4 ⟨697, 698, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_89 :
    ltS55_boxOk 4 ⟨698, 699, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_90 :
    ltS55_boxOk 4 ⟨699, 700, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_91 :
    ltS55_boxOk 4 ⟨700, 701, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_92 :
    ltS55_boxOk 4 ⟨701, 702, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_93 :
    ltS55_boxOk 4 ⟨702, 703, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_94 :
    ltS55_boxOk 4 ⟨703, 704, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_95 :
    ltS55_boxOk 4 ⟨704, 705, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_96 :
    ltS55_boxOk 4 ⟨705, 706, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_97 :
    ltS55_boxOk 4 ⟨706, 707, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_98 :
    ltS55_boxOk 4 ⟨707, 708, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_99 :
    ltS55_boxOk 4 ⟨708, 709, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_100 :
    ltS55_boxOk 4 ⟨709, 710, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_101 :
    ltS55_boxOk 4 ⟨710, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_102 :
    ltS55_boxOk 4 ⟨711, 712, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_103 :
    ltS55_boxOk 4 ⟨712, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_104 :
    ltS55_boxOk 4 ⟨713, 714, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_105 :
    ltS55_boxOk 4 ⟨714, 715, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_106 :
    ltS55_boxOk 4 ⟨715, 716, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_107 :
    ltS55_boxOk 4 ⟨716, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_108 :
    ltS55_boxOk 4 ⟨717, 718, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_109 :
    ltS55_boxOk 4 ⟨718, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_110 :
    ltS55_boxOk 4 ⟨719, 720, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_111 :
    ltS55_boxOk 4 ⟨720, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_112 :
    ltS55_boxOk 4 ⟨721, 722, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_113 :
    ltS55_boxOk 4 ⟨722, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_114 :
    ltS55_boxOk 4 ⟨723, 724, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_115 :
    ltS55_boxOk 4 ⟨724, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_116 :
    ltS55_boxOk 4 ⟨725, 726, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_117 :
    ltS55_boxOk 4 ⟨726, 727, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_118 :
    ltS55_boxOk 4 ⟨727, 728, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_119 :
    ltS55_boxOk 4 ⟨728, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_120 :
    ltS55_boxOk 4 ⟨729, 730, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_121 :
    ltS55_boxOk 4 ⟨730, 731, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_122 :
    ltS55_boxOk 4 ⟨731, 732, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_123 :
    ltS55_boxOk 4 ⟨732, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_124 :
    ltS55_boxOk 4 ⟨733, 734, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_125 :
    ltS55_boxOk 4 ⟨734, 735, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_126 :
    ltS55_boxOk 4 ⟨735, 736, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_127 :
    ltS55_boxOk 4 ⟨736, 737, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_128 :
    ltS55_boxOk 4 ⟨737, 738, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_129 :
    ltS55_boxOk 4 ⟨738, 739, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_130 :
    ltS55_boxOk 4 ⟨739, 740, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_131 :
    ltS55_boxOk 4 ⟨740, 741, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_132 :
    ltS55_boxOk 4 ⟨741, 742, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_133 :
    ltS55_boxOk 4 ⟨742, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_134 :
    ltS55_boxOk 4 ⟨743, 744, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_135 :
    ltS55_boxOk 4 ⟨744, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_136 :
    ltS55_boxOk 4 ⟨745, 746, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_137 :
    ltS55_boxOk 4 ⟨746, 747, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_138 :
    ltS55_boxOk 4 ⟨747, 748, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_139 :
    ltS55_boxOk 4 ⟨748, 749, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_140 :
    ltS55_boxOk 4 ⟨749, 750, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_141 :
    ltS55_boxOk 4 ⟨750, 751, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_142 :
    ltS55_boxOk 4 ⟨751, 752, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_143 :
    ltS55_boxOk 4 ⟨752, 753, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_144 :
    ltS55_boxOk 4 ⟨753, 754, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_145 :
    ltS55_boxOk 4 ⟨754, 755, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_146 :
    ltS55_boxOk 4 ⟨755, 756, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_147 :
    ltS55_boxOk 4 ⟨756, 757, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_148 :
    ltS55_boxOk 4 ⟨757, 758, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_149 :
    ltS55_boxOk 4 ⟨758, 759, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_150 :
    ltS55_boxOk 4 ⟨759, 760, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_151 :
    ltS55_boxOk 4 ⟨760, 761, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_152 :
    ltS55_boxOk 4 ⟨761, 762, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_153 :
    ltS55_boxOk 4 ⟨762, 763, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_154 :
    ltS55_boxOk 4 ⟨763, 764, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_155 :
    ltS55_boxOk 4 ⟨764, 765, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_156 :
    ltS55_boxOk 4 ⟨765, 766, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_157 :
    ltS55_boxOk 4 ⟨766, 767, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_158 :
    ltS55_boxOk 4 ⟨767, 768, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_159 :
    ltS55_boxOk 4 ⟨768, 769, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_160 :
    ltS55_boxOk 4 ⟨769, 770, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_161 :
    ltS55_boxOk 4 ⟨770, 771, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_162 :
    ltS55_boxOk 4 ⟨771, 772, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_163 :
    ltS55_boxOk 4 ⟨772, 773, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_164 :
    ltS55_boxOk 4 ⟨773, 774, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_165 :
    ltS55_boxOk 4 ⟨774, 775, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_166 :
    ltS55_boxOk 4 ⟨775, 776, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_167 :
    ltS55_boxOk 4 ⟨776, 777, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_168 :
    ltS55_boxOk 4 ⟨777, 778, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_169 :
    ltS55_boxOk 4 ⟨389, 390, 64, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_170 :
    ltS55_boxOk 4 ⟨390, 391, 64, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_171 :
    ltS55_boxOk 4 ⟨391, 392, 64, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_172 :
    ltS55_boxOk 4 ⟨392, 393, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_173 :
    ltS55_boxOk 4 ⟨393, 394, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_174 :
    ltS55_boxOk 4 ⟨394, 395, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_175 :
    ltS55_boxOk 4 ⟨395, 396, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_176 :
    ltS55_boxOk 4 ⟨396, 397, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_177 :
    ltS55_boxOk 4 ⟨397, 398, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_178 :
    ltS55_boxOk 4 ⟨398, 399, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_179 :
    ltS55_boxOk 4 ⟨399, 400, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_180 :
    ltS55_boxOk 4 ⟨400, 401, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_181 :
    ltS55_boxOk 4 ⟨401, 402, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_182 :
    ltS55_boxOk 4 ⟨402, 403, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_183 :
    ltS55_boxOk 4 ⟨403, 404, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_184 :
    ltS55_boxOk 4 ⟨404, 405, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_185 :
    ltS55_boxOk 4 ⟨405, 406, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_186 :
    ltS55_boxOk 4 ⟨406, 407, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_187 :
    ltS55_boxOk 4 ⟨407, 408, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_188 :
    ltS55_boxOk 4 ⟨408, 409, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_189 :
    ltS55_boxOk 4 ⟨409, 410, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_190 :
    ltS55_boxOk 4 ⟨410, 411, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_191 :
    ltS55_boxOk 4 ⟨411, 412, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_192 :
    ltS55_boxOk 4 ⟨412, 413, 64, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_193 :
    ltS55_boxOk 4 ⟨413, 414, 64, 27, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_194 :
    ltS55_boxOk 4 ⟨828, 829, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_195 :
    ltS55_boxOk 4 ⟨829, 830, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_196 :
    ltS55_boxOk 4 ⟨830, 831, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_197 :
    ltS55_boxOk 4 ⟨831, 832, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_198 :
    ltS55_boxOk 4 ⟨832, 833, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_199 :
    ltS55_boxOk 4 ⟨833, 834, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_200 :
    ltS55_boxOk 4 ⟨834, 835, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_201 :
    ltS55_boxOk 4 ⟨835, 836, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_202 :
    ltS55_boxOk 4 ⟨836, 837, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_203 :
    ltS55_boxOk 4 ⟨837, 838, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_204 :
    ltS55_boxOk 4 ⟨838, 839, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_205 :
    ltS55_boxOk 4 ⟨839, 840, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_206 :
    ltS55_boxOk 4 ⟨840, 841, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_207 :
    ltS55_boxOk 4 ⟨841, 842, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_208 :
    ltS55_boxOk 4 ⟨842, 843, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_209 :
    ltS55_boxOk 4 ⟨843, 844, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_210 :
    ltS55_boxOk 4 ⟨844, 845, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_211 :
    ltS55_boxOk 4 ⟨845, 846, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_212 :
    ltS55_boxOk 4 ⟨846, 847, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_213 :
    ltS55_boxOk 4 ⟨847, 848, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_214 :
    ltS55_boxOk 4 ⟨848, 849, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_215 :
    ltS55_boxOk 4 ⟨849, 850, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_216 :
    ltS55_boxOk 4 ⟨850, 851, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_217 :
    ltS55_boxOk 4 ⟨851, 852, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_218 :
    ltS55_boxOk 4 ⟨852, 853, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_219 :
    ltS55_boxOk 4 ⟨853, 854, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_220 :
    ltS55_boxOk 4 ⟨854, 855, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_221 :
    ltS55_boxOk 4 ⟨855, 856, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_222 :
    ltS55_boxOk 4 ⟨856, 857, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_223 :
    ltS55_boxOk 4 ⟨857, 858, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_224 :
    ltS55_boxOk 4 ⟨858, 859, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_225 :
    ltS55_boxOk 4 ⟨859, 860, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_226 :
    ltS55_boxOk 4 ⟨860, 861, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_227 :
    ltS55_boxOk 4 ⟨861, 862, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_228 :
    ltS55_boxOk 4 ⟨862, 863, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_229 :
    ltS55_boxOk 4 ⟨863, 864, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_230 :
    ltS55_boxOk 4 ⟨864, 865, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_231 :
    ltS55_boxOk 4 ⟨865, 866, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_232 :
    ltS55_boxOk 4 ⟨866, 867, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_233 :
    ltS55_boxOk 4 ⟨867, 868, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_234 :
    ltS55_boxOk 4 ⟨868, 869, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_235 :
    ltS55_boxOk 4 ⟨869, 870, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_236 :
    ltS55_boxOk 4 ⟨870, 871, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_237 :
    ltS55_boxOk 4 ⟨871, 872, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_238 :
    ltS55_boxOk 4 ⟨872, 873, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_239 :
    ltS55_boxOk 4 ⟨873, 874, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_240 :
    ltS55_boxOk 4 ⟨874, 875, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_241 :
    ltS55_boxOk 4 ⟨875, 876, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_242 :
    ltS55_boxOk 4 ⟨876, 877, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_243 :
    ltS55_boxOk 4 ⟨877, 878, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_244 :
    ltS55_boxOk 4 ⟨878, 879, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_245 :
    ltS55_boxOk 4 ⟨879, 880, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_246 :
    ltS55_boxOk 4 ⟨880, 881, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_247 :
    ltS55_boxOk 4 ⟨881, 882, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_248 :
    ltS55_boxOk 4 ⟨882, 883, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_249 :
    ltS55_boxOk 4 ⟨883, 884, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_250 :
    ltS55_boxOk 4 ⟨884, 885, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_251 :
    ltS55_boxOk 4 ⟨885, 886, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_252 :
    ltS55_boxOk 4 ⟨886, 887, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_253 :
    ltS55_boxOk 4 ⟨887, 888, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_254 :
    ltS55_boxOk 4 ⟨888, 889, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_255 :
    ltS55_boxOk 4 ⟨889, 890, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_256 :
    ltS55_boxOk 4 ⟨890, 891, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_257 :
    ltS55_boxOk 4 ⟨891, 892, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_258 :
    ltS55_boxOk 4 ⟨892, 893, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_259 :
    ltS55_boxOk 4 ⟨893, 894, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_260 :
    ltS55_boxOk 4 ⟨894, 895, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_261 :
    ltS55_boxOk 4 ⟨895, 896, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_262 :
    ltS55_boxOk 4 ⟨896, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_263 :
    ltS55_boxOk 4 ⟨897, 898, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_264 :
    ltS55_boxOk 4 ⟨898, 899, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_265 :
    ltS55_boxOk 4 ⟨899, 900, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_266 :
    ltS55_boxOk 4 ⟨900, 901, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_267 :
    ltS55_boxOk 4 ⟨901, 902, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_268 :
    ltS55_boxOk 4 ⟨902, 903, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_269 :
    ltS55_boxOk 4 ⟨903, 904, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_270 :
    ltS55_boxOk 4 ⟨904, 905, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_271 :
    ltS55_boxOk 4 ⟨905, 906, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_272 :
    ltS55_boxOk 4 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_273 :
    ltS55_boxOk 4 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_274 :
    ltS55_boxOk 4 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_275 :
    ltS55_boxOk 4 ⟨909, 910, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_276 :
    ltS55_boxOk 4 ⟨910, 911, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_277 :
    ltS55_boxOk 4 ⟨911, 912, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_278 :
    ltS55_boxOk 4 ⟨912, 913, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_279 :
    ltS55_boxOk 4 ⟨913, 914, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_280 :
    ltS55_boxOk 4 ⟨914, 915, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_281 :
    ltS55_boxOk 4 ⟨915, 916, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_282 :
    ltS55_boxOk 4 ⟨916, 917, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_283 :
    ltS55_boxOk 4 ⟨917, 918, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_284 :
    ltS55_boxOk 4 ⟨918, 919, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_285 :
    ltS55_boxOk 4 ⟨919, 920, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_286 :
    ltS55_boxOk 4 ⟨920, 921, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_287 :
    ltS55_boxOk 4 ⟨921, 922, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_288 :
    ltS55_boxOk 4 ⟨922, 923, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_289 :
    ltS55_boxOk 4 ⟨923, 924, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_290 :
    ltS55_boxOk 4 ⟨924, 925, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_291 :
    ltS55_boxOk 4 ⟨925, 926, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_292 :
    ltS55_boxOk 4 ⟨926, 927, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_293 :
    ltS55_boxOk 4 ⟨927, 928, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_294 :
    ltS55_boxOk 4 ⟨928, 929, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_295 :
    ltS55_boxOk 4 ⟨929, 930, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_296 :
    ltS55_boxOk 4 ⟨930, 931, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_297 :
    ltS55_boxOk 4 ⟨931, 932, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_298 :
    ltS55_boxOk 4 ⟨932, 933, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_299 :
    ltS55_boxOk 4 ⟨933, 934, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_300 :
    ltS55_boxOk 4 ⟨934, 935, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_301 :
    ltS55_boxOk 4 ⟨935, 936, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_302 :
    ltS55_boxOk 4 ⟨936, 937, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_303 :
    ltS55_boxOk 4 ⟨937, 938, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_304 :
    ltS55_boxOk 4 ⟨938, 939, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_305 :
    ltS55_boxOk 4 ⟨939, 940, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_306 :
    ltS55_boxOk 4 ⟨940, 941, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_307 :
    ltS55_boxOk 4 ⟨941, 942, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_308 :
    ltS55_boxOk 4 ⟨471, 472, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_309 :
    ltS55_boxOk 4 ⟨472, 473, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_310 :
    ltS55_boxOk 4 ⟨473, 474, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_311 :
    ltS55_boxOk 4 ⟨474, 475, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_312 :
    ltS55_boxOk 4 ⟨475, 476, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_313 :
    ltS55_boxOk 4 ⟨476, 477, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_314 :
    ltS55_boxOk 4 ⟨477, 478, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_315 :
    ltS55_boxOk 4 ⟨478, 479, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_316 :
    ltS55_boxOk 4 ⟨479, 480, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_317 :
    ltS55_boxOk 4 ⟨480, 481, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_318 :
    ltS55_boxOk 4 ⟨481, 482, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_319 :
    ltS55_boxOk 4 ⟨482, 483, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_320 :
    ltS55_boxOk 4 ⟨483, 484, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_321 :
    ltS55_boxOk 4 ⟨484, 485, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_322 :
    ltS55_boxOk 4 ⟨485, 486, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_323 :
    ltS55_boxOk 4 ⟨486, 487, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_324 :
    ltS55_boxOk 4 ⟨487, 488, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_325 :
    ltS55_boxOk 4 ⟨488, 489, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_326 :
    ltS55_boxOk 4 ⟨489, 490, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_327 :
    ltS55_boxOk 4 ⟨490, 491, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_328 :
    ltS55_boxOk 4 ⟨491, 492, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_329 :
    ltS55_boxOk 4 ⟨492, 493, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_330 :
    ltS55_boxOk 4 ⟨493, 494, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_331 :
    ltS55_boxOk 4 ⟨494, 495, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_332 :
    ltS55_boxOk 4 ⟨495, 496, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_333 :
    ltS55_boxOk 4 ⟨496, 497, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_334 :
    ltS55_boxOk 4 ⟨497, 498, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_335 :
    ltS55_boxOk 4 ⟨498, 499, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_336 :
    ltS55_boxOk 4 ⟨499, 501, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_337 :
    ltS55_boxOk 4 ⟨501, 503, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_338 :
    ltS55_boxOk 4 ⟨503, 505, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_339 :
    ltS55_boxOk 4 ⟨505, 507, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_340 :
    ltS55_boxOk 4 ⟨507, 509, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_341 :
    ltS55_boxOk 4 ⟨509, 511, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_342 :
    ltS55_boxOk 4 ⟨511, 513, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_343 :
    ltS55_boxOk 4 ⟨513, 515, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_344 :
    ltS55_boxOk 4 ⟨515, 517, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_345 :
    ltS55_boxOk 4 ⟨517, 519, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_346 :
    ltS55_boxOk 4 ⟨519, 521, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_347 :
    ltS55_boxOk 4 ⟨521, 523, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_348 :
    ltS55_boxOk 4 ⟨523, 525, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_349 :
    ltS55_boxOk 4 ⟨525, 527, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_350 :
    ltS55_boxOk 4 ⟨527, 529, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_351 :
    ltS55_boxOk 4 ⟨529, 531, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_352 :
    ltS55_boxOk 4 ⟨531, 533, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_353 :
    ltS55_boxOk 4 ⟨533, 535, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_354 :
    ltS55_boxOk 4 ⟨535, 537, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_355 :
    ltS55_boxOk 4 ⟨537, 539, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_356 :
    ltS55_boxOk 4 ⟨539, 541, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_357 :
    ltS55_boxOk 4 ⟨541, 543, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_358 :
    ltS55_boxOk 4 ⟨543, 545, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_359 :
    ltS55_boxOk 4 ⟨545, 547, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_360 :
    ltS55_boxOk 4 ⟨547, 551, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_361 :
    ltS55_boxOk 4 ⟨551, 555, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_362 :
    ltS55_boxOk 4 ⟨555, 559, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_363 :
    ltS55_boxOk 4 ⟨559, 563, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_364 :
    ltS55_boxOk 4 ⟨563, 567, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_365 :
    ltS55_boxOk 4 ⟨567, 571, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_366 :
    ltS55_boxOk 4 ⟨571, 575, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_367 :
    ltS55_boxOk 4 ⟨575, 579, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_368 :
    ltS55_boxOk 4 ⟨579, 583, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_369 :
    ltS55_boxOk 4 ⟨583, 587, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_370 :
    ltS55_boxOk 4 ⟨587, 591, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_371 :
    ltS55_boxOk 4 ⟨591, 595, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_372 :
    ltS55_boxOk 4 ⟨595, 599, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_373 :
    ltS55_boxOk 4 ⟨599, 603, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_374 :
    ltS55_boxOk 4 ⟨603, 607, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_375 :
    ltS55_boxOk 4 ⟨607, 611, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_376 :
    ltS55_boxOk 4 ⟨611, 615, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_377 :
    ltS55_boxOk 4 ⟨615, 619, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_378 :
    ltS55_boxOk 4 ⟨619, 623, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_379 :
    ltS55_boxOk 4 ⟨623, 627, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_380 :
    ltS55_boxOk 4 ⟨627, 635, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_381 :
    ltS55_boxOk 4 ⟨635, 643, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_382 :
    ltS55_boxOk 4 ⟨643, 651, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_383 :
    ltS55_boxOk 4 ⟨651, 659, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_384 :
    ltS55_boxOk 4 ⟨659, 667, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_385 :
    ltS55_boxOk 4 ⟨667, 675, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_386 :
    ltS55_boxOk 4 ⟨675, 683, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_387 :
    ltS55_boxOk 4 ⟨683, 691, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_388 :
    ltS55_boxOk 4 ⟨691, 699, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_389 :
    ltS55_boxOk 4 ⟨699, 707, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_390 :
    ltS55_boxOk 4 ⟨707, 715, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_391 :
    ltS55_boxOk 4 ⟨715, 723, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_392 :
    ltS55_boxOk 4 ⟨723, 731, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_393 :
    ltS55_boxOk 4 ⟨731, 739, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_394 :
    ltS55_boxOk 4 ⟨739, 747, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_395 :
    ltS55_boxOk 4 ⟨747, 755, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_396 :
    ltS55_boxOk 4 ⟨755, 763, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_397 :
    ltS55_boxOk 4 ⟨763, 779, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_398 :
    ltS55_boxOk 4 ⟨779, 795, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_399 :
    ltS55_boxOk 4 ⟨795, 811, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_400 :
    ltS55_boxOk 4 ⟨811, 827, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_401 :
    ltS55_boxOk 4 ⟨827, 843, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_402 :
    ltS55_boxOk 4 ⟨843, 859, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_403 :
    ltS55_boxOk 4 ⟨859, 875, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_404 :
    ltS55_boxOk 4 ⟨875, 891, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_405 :
    ltS55_boxOk 4 ⟨891, 907, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_406 :
    ltS55_boxOk 4 ⟨907, 923, 64, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_407 :
    ltS55_boxOk 4 ⟨923, 939, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_408 :
    ltS55_boxOk 4 ⟨939, 955, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_409 :
    ltS55_boxOk 4 ⟨955, 971, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_410 :
    ltS55_boxOk 4 ⟨971, 987, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_411 :
    ltS55_boxOk 4 ⟨987, 1019, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_412 :
    ltS55_boxOk 4 ⟨1019, 1051, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_413 :
    ltS55_boxOk 4 ⟨1051, 1083, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_414 :
    ltS55_boxOk 4 ⟨1083, 1115, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_415 :
    ltS55_boxOk 4 ⟨1115, 1147, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_416 :
    ltS55_boxOk 4 ⟨1147, 1179, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_417 :
    ltS55_boxOk 4 ⟨1179, 1211, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_418 :
    ltS55_boxOk 4 ⟨1211, 1243, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_419 :
    ltS55_boxOk 4 ⟨1243, 1275, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_420 :
    ltS55_boxOk 4 ⟨1275, 1307, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_421 :
    ltS55_boxOk 4 ⟨1307, 1339, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_422 :
    ltS55_boxOk 4 ⟨1339, 1371, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_423 :
    ltS55_boxOk 4 ⟨1371, 1403, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_424 :
    ltS55_boxOk 4 ⟨1403, 1467, 64, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_425 :
    ltS55_boxOk 4 ⟨1467, 1531, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_426 :
    ltS55_boxOk 4 ⟨1531, 1595, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_427 :
    ltS55_boxOk 4 ⟨1595, 1659, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_428 :
    ltS55_boxOk 4 ⟨1659, 1723, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_429 :
    ltS55_boxOk 4 ⟨1723, 1787, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_430 :
    ltS55_boxOk 4 ⟨1787, 1851, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_431 :
    ltS55_boxOk 4 ⟨1851, 1915, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_432 :
    ltS55_boxOk 4 ⟨1915, 1979, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_433 :
    ltS55_boxOk 4 ⟨1979, 2043, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_434 :
    ltS55_boxOk 4 ⟨2043, 2107, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_435 :
    ltS55_boxOk 4 ⟨2107, 2235, 64, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_436 :
    ltS55_boxOk 4 ⟨2235, 2363, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_437 :
    ltS55_boxOk 4 ⟨2363, 2491, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_438 :
    ltS55_boxOk 4 ⟨2491, 2619, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_439 :
    ltS55_boxOk 4 ⟨2619, 2747, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_440 :
    ltS55_boxOk 4 ⟨2747, 2875, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_441 :
    ltS55_boxOk 4 ⟨2875, 3003, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_442 :
    ltS55_boxOk 4 ⟨3003, 3131, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_443 :
    ltS55_boxOk 4 ⟨3131, 3259, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_444 :
    ltS55_boxOk 4 ⟨3259, 3387, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_445 :
    ltS55_boxOk 4 ⟨3387, 3515, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_446 :
    ltS55_boxOk 4 ⟨3515, 3771, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_447 :
    ltS55_boxOk 4 ⟨3771, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp4_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      1340 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      5 1 (ltS55_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_59 <|
  hr
private theorem ltS55_sp4_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      729 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      1340 256 (ltS55_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_119 <|
  hr
private theorem ltS55_sp4_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      400 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      729 128 (ltS55_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_179 <|
  hr
private theorem ltS55_sp4_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      874 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      400 64 (ltS55_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_239 <|
  hr
private theorem ltS55_sp4_ok_s4 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      934 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      874 128 (ltS55_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_299 <|
  hr
private theorem ltS55_sp4_ok_s5 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      547 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      934 128 (ltS55_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_359 <|
  hr
private theorem ltS55_sp4_ok_s6 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      1275 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      547 64 (ltS55_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_419 <|
  hr
private theorem ltS55_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      1275 64 ltS55_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp4_447 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS55_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      4 60 1
      5 1 ltS55_sp4_boxes = true :=
  ltS55_sp4_ok_s0 <|
  ltS55_sp4_ok_s1 <|
  ltS55_sp4_ok_s2 <|
  ltS55_sp4_ok_s3 <|
  ltS55_sp4_ok_s4 <|
  ltS55_sp4_ok_s5 <|
  ltS55_sp4_ok_s6 <|
  ltS55_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
