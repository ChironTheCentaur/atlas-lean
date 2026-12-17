/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS62Core

/-!
# Single Spin Chunk 1 for `[0.51560, 0.51590] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS62` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS62_sp4_0 :
    ltS62_boxOk 4 ⟨1280, 1281, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_1 :
    ltS62_boxOk 4 ⟨1281, 1282, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_2 :
    ltS62_boxOk 4 ⟨1282, 1283, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_3 :
    ltS62_boxOk 4 ⟨1283, 1284, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_4 :
    ltS62_boxOk 4 ⟨1284, 1285, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_5 :
    ltS62_boxOk 4 ⟨1285, 1286, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_6 :
    ltS62_boxOk 4 ⟨1286, 1287, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_7 :
    ltS62_boxOk 4 ⟨1287, 1288, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_8 :
    ltS62_boxOk 4 ⟨1288, 1289, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_9 :
    ltS62_boxOk 4 ⟨1289, 1290, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_10 :
    ltS62_boxOk 4 ⟨645, 646, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_11 :
    ltS62_boxOk 4 ⟨646, 647, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_12 :
    ltS62_boxOk 4 ⟨647, 648, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_13 :
    ltS62_boxOk 4 ⟨648, 649, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_14 :
    ltS62_boxOk 4 ⟨649, 650, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_15 :
    ltS62_boxOk 4 ⟨650, 651, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_16 :
    ltS62_boxOk 4 ⟨651, 652, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_17 :
    ltS62_boxOk 4 ⟨652, 653, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_18 :
    ltS62_boxOk 4 ⟨653, 654, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_19 :
    ltS62_boxOk 4 ⟨654, 655, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_20 :
    ltS62_boxOk 4 ⟨655, 656, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_21 :
    ltS62_boxOk 4 ⟨656, 657, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_22 :
    ltS62_boxOk 4 ⟨657, 658, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_23 :
    ltS62_boxOk 4 ⟨658, 659, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_24 :
    ltS62_boxOk 4 ⟨659, 660, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_25 :
    ltS62_boxOk 4 ⟨660, 661, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_26 :
    ltS62_boxOk 4 ⟨661, 662, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_27 :
    ltS62_boxOk 4 ⟨662, 663, 128, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_28 :
    ltS62_boxOk 4 ⟨1326, 1327, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_29 :
    ltS62_boxOk 4 ⟨1327, 1328, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_30 :
    ltS62_boxOk 4 ⟨1328, 1329, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_31 :
    ltS62_boxOk 4 ⟨1329, 1330, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_32 :
    ltS62_boxOk 4 ⟨1330, 1331, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_33 :
    ltS62_boxOk 4 ⟨1331, 1332, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_34 :
    ltS62_boxOk 4 ⟨1332, 1333, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_35 :
    ltS62_boxOk 4 ⟨1333, 1334, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_36 :
    ltS62_boxOk 4 ⟨1334, 1335, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_37 :
    ltS62_boxOk 4 ⟨1335, 1336, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_38 :
    ltS62_boxOk 4 ⟨1336, 1337, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_39 :
    ltS62_boxOk 4 ⟨1337, 1338, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_40 :
    ltS62_boxOk 4 ⟨1338, 1339, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_41 :
    ltS62_boxOk 4 ⟨1339, 1340, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_42 :
    ltS62_boxOk 4 ⟨1340, 1341, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_43 :
    ltS62_boxOk 4 ⟨1341, 1342, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_44 :
    ltS62_boxOk 4 ⟨1342, 1343, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_45 :
    ltS62_boxOk 4 ⟨1343, 1344, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_46 :
    ltS62_boxOk 4 ⟨1344, 1345, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_47 :
    ltS62_boxOk 4 ⟨1345, 1346, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_48 :
    ltS62_boxOk 4 ⟨1346, 1347, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_49 :
    ltS62_boxOk 4 ⟨1347, 1348, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_50 :
    ltS62_boxOk 4 ⟨1348, 1349, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_51 :
    ltS62_boxOk 4 ⟨1349, 1350, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_52 :
    ltS62_boxOk 4 ⟨1350, 1351, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_53 :
    ltS62_boxOk 4 ⟨1351, 1352, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_54 :
    ltS62_boxOk 4 ⟨1352, 1353, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_55 :
    ltS62_boxOk 4 ⟨1353, 1354, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_56 :
    ltS62_boxOk 4 ⟨1354, 1355, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_57 :
    ltS62_boxOk 4 ⟨1355, 1356, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_58 :
    ltS62_boxOk 4 ⟨1356, 1357, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_59 :
    ltS62_boxOk 4 ⟨1357, 1358, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_60 :
    ltS62_boxOk 4 ⟨1358, 1359, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_61 :
    ltS62_boxOk 4 ⟨1359, 1360, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_62 :
    ltS62_boxOk 4 ⟨1360, 1361, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_63 :
    ltS62_boxOk 4 ⟨1361, 1362, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_64 :
    ltS62_boxOk 4 ⟨1362, 1363, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_65 :
    ltS62_boxOk 4 ⟨1363, 1364, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_66 :
    ltS62_boxOk 4 ⟨1364, 1365, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_67 :
    ltS62_boxOk 4 ⟨1365, 1366, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_68 :
    ltS62_boxOk 4 ⟨1366, 1367, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_69 :
    ltS62_boxOk 4 ⟨1367, 1368, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_70 :
    ltS62_boxOk 4 ⟨1368, 1369, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_71 :
    ltS62_boxOk 4 ⟨1369, 1370, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_72 :
    ltS62_boxOk 4 ⟨1370, 1371, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_73 :
    ltS62_boxOk 4 ⟨1371, 1372, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_74 :
    ltS62_boxOk 4 ⟨1372, 1373, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_75 :
    ltS62_boxOk 4 ⟨1373, 1374, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_76 :
    ltS62_boxOk 4 ⟨1374, 1375, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_77 :
    ltS62_boxOk 4 ⟨1375, 1376, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_78 :
    ltS62_boxOk 4 ⟨1376, 1377, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_79 :
    ltS62_boxOk 4 ⟨1377, 1378, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_80 :
    ltS62_boxOk 4 ⟨1378, 1379, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_81 :
    ltS62_boxOk 4 ⟨1379, 1380, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_82 :
    ltS62_boxOk 4 ⟨1380, 1381, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_83 :
    ltS62_boxOk 4 ⟨1381, 1382, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_84 :
    ltS62_boxOk 4 ⟨1382, 1383, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_85 :
    ltS62_boxOk 4 ⟨1383, 1384, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_86 :
    ltS62_boxOk 4 ⟨1384, 1385, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_87 :
    ltS62_boxOk 4 ⟨1385, 1386, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_88 :
    ltS62_boxOk 4 ⟨693, 694, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_89 :
    ltS62_boxOk 4 ⟨694, 695, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_90 :
    ltS62_boxOk 4 ⟨695, 696, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_91 :
    ltS62_boxOk 4 ⟨696, 697, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_92 :
    ltS62_boxOk 4 ⟨697, 698, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_93 :
    ltS62_boxOk 4 ⟨698, 699, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_94 :
    ltS62_boxOk 4 ⟨699, 700, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_95 :
    ltS62_boxOk 4 ⟨700, 701, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_96 :
    ltS62_boxOk 4 ⟨701, 702, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_97 :
    ltS62_boxOk 4 ⟨702, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_98 :
    ltS62_boxOk 4 ⟨703, 704, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_99 :
    ltS62_boxOk 4 ⟨704, 705, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_100 :
    ltS62_boxOk 4 ⟨705, 706, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_101 :
    ltS62_boxOk 4 ⟨706, 707, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_102 :
    ltS62_boxOk 4 ⟨707, 708, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_103 :
    ltS62_boxOk 4 ⟨708, 709, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_104 :
    ltS62_boxOk 4 ⟨709, 710, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_105 :
    ltS62_boxOk 4 ⟨710, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_106 :
    ltS62_boxOk 4 ⟨711, 712, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_107 :
    ltS62_boxOk 4 ⟨712, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_108 :
    ltS62_boxOk 4 ⟨713, 714, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_109 :
    ltS62_boxOk 4 ⟨714, 715, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_110 :
    ltS62_boxOk 4 ⟨715, 716, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_111 :
    ltS62_boxOk 4 ⟨716, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_112 :
    ltS62_boxOk 4 ⟨717, 718, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_113 :
    ltS62_boxOk 4 ⟨718, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_114 :
    ltS62_boxOk 4 ⟨719, 720, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_115 :
    ltS62_boxOk 4 ⟨720, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_116 :
    ltS62_boxOk 4 ⟨721, 722, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_117 :
    ltS62_boxOk 4 ⟨722, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_118 :
    ltS62_boxOk 4 ⟨723, 724, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_119 :
    ltS62_boxOk 4 ⟨724, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_120 :
    ltS62_boxOk 4 ⟨725, 726, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_121 :
    ltS62_boxOk 4 ⟨726, 727, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_122 :
    ltS62_boxOk 4 ⟨727, 729, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_123 :
    ltS62_boxOk 4 ⟨729, 731, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_124 :
    ltS62_boxOk 4 ⟨731, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_125 :
    ltS62_boxOk 4 ⟨733, 735, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_126 :
    ltS62_boxOk 4 ⟨735, 737, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_127 :
    ltS62_boxOk 4 ⟨737, 739, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_128 :
    ltS62_boxOk 4 ⟨739, 741, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_129 :
    ltS62_boxOk 4 ⟨741, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_130 :
    ltS62_boxOk 4 ⟨743, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_131 :
    ltS62_boxOk 4 ⟨745, 747, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_132 :
    ltS62_boxOk 4 ⟨747, 749, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_133 :
    ltS62_boxOk 4 ⟨749, 751, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_134 :
    ltS62_boxOk 4 ⟨751, 753, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_135 :
    ltS62_boxOk 4 ⟨753, 755, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_136 :
    ltS62_boxOk 4 ⟨755, 757, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_137 :
    ltS62_boxOk 4 ⟨757, 759, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_138 :
    ltS62_boxOk 4 ⟨759, 761, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_139 :
    ltS62_boxOk 4 ⟨761, 763, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_140 :
    ltS62_boxOk 4 ⟨763, 765, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_141 :
    ltS62_boxOk 4 ⟨765, 767, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_142 :
    ltS62_boxOk 4 ⟨767, 769, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_143 :
    ltS62_boxOk 4 ⟨769, 771, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_144 :
    ltS62_boxOk 4 ⟨771, 773, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_145 :
    ltS62_boxOk 4 ⟨773, 775, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_146 :
    ltS62_boxOk 4 ⟨775, 777, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_147 :
    ltS62_boxOk 4 ⟨777, 779, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_148 :
    ltS62_boxOk 4 ⟨779, 781, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_149 :
    ltS62_boxOk 4 ⟨781, 783, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_150 :
    ltS62_boxOk 4 ⟨783, 785, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_151 :
    ltS62_boxOk 4 ⟨785, 787, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_152 :
    ltS62_boxOk 4 ⟨787, 789, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_153 :
    ltS62_boxOk 4 ⟨789, 791, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_154 :
    ltS62_boxOk 4 ⟨791, 793, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_155 :
    ltS62_boxOk 4 ⟨793, 795, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_156 :
    ltS62_boxOk 4 ⟨795, 797, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_157 :
    ltS62_boxOk 4 ⟨797, 799, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_158 :
    ltS62_boxOk 4 ⟨799, 801, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_159 :
    ltS62_boxOk 4 ⟨801, 803, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_160 :
    ltS62_boxOk 4 ⟨803, 805, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_161 :
    ltS62_boxOk 4 ⟨805, 807, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_162 :
    ltS62_boxOk 4 ⟨807, 809, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_163 :
    ltS62_boxOk 4 ⟨809, 811, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_164 :
    ltS62_boxOk 4 ⟨811, 813, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_165 :
    ltS62_boxOk 4 ⟨813, 815, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_166 :
    ltS62_boxOk 4 ⟨815, 817, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_167 :
    ltS62_boxOk 4 ⟨817, 819, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_168 :
    ltS62_boxOk 4 ⟨819, 821, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_169 :
    ltS62_boxOk 4 ⟨821, 823, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_170 :
    ltS62_boxOk 4 ⟨823, 825, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_171 :
    ltS62_boxOk 4 ⟨825, 827, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_172 :
    ltS62_boxOk 4 ⟨827, 829, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_173 :
    ltS62_boxOk 4 ⟨829, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_174 :
    ltS62_boxOk 4 ⟨831, 833, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_175 :
    ltS62_boxOk 4 ⟨833, 835, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_176 :
    ltS62_boxOk 4 ⟨835, 837, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_177 :
    ltS62_boxOk 4 ⟨837, 839, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_178 :
    ltS62_boxOk 4 ⟨839, 841, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_179 :
    ltS62_boxOk 4 ⟨841, 843, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_180 :
    ltS62_boxOk 4 ⟨843, 845, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_181 :
    ltS62_boxOk 4 ⟨845, 847, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_182 :
    ltS62_boxOk 4 ⟨847, 849, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_183 :
    ltS62_boxOk 4 ⟨849, 851, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_184 :
    ltS62_boxOk 4 ⟨851, 853, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_185 :
    ltS62_boxOk 4 ⟨853, 855, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_186 :
    ltS62_boxOk 4 ⟨855, 857, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_187 :
    ltS62_boxOk 4 ⟨857, 859, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_188 :
    ltS62_boxOk 4 ⟨859, 861, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_189 :
    ltS62_boxOk 4 ⟨861, 863, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_190 :
    ltS62_boxOk 4 ⟨863, 865, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_191 :
    ltS62_boxOk 4 ⟨865, 867, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_192 :
    ltS62_boxOk 4 ⟨867, 869, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_193 :
    ltS62_boxOk 4 ⟨869, 871, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_194 :
    ltS62_boxOk 4 ⟨871, 873, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_195 :
    ltS62_boxOk 4 ⟨873, 875, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_196 :
    ltS62_boxOk 4 ⟨875, 877, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_197 :
    ltS62_boxOk 4 ⟨877, 879, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_198 :
    ltS62_boxOk 4 ⟨879, 881, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_199 :
    ltS62_boxOk 4 ⟨881, 883, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_200 :
    ltS62_boxOk 4 ⟨883, 885, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_201 :
    ltS62_boxOk 4 ⟨885, 887, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_202 :
    ltS62_boxOk 4 ⟨887, 889, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_203 :
    ltS62_boxOk 4 ⟨889, 891, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_204 :
    ltS62_boxOk 4 ⟨891, 893, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_205 :
    ltS62_boxOk 4 ⟨893, 895, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_206 :
    ltS62_boxOk 4 ⟨895, 897, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_207 :
    ltS62_boxOk 4 ⟨897, 899, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_208 :
    ltS62_boxOk 4 ⟨899, 901, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_209 :
    ltS62_boxOk 4 ⟨901, 903, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_210 :
    ltS62_boxOk 4 ⟨903, 905, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_211 :
    ltS62_boxOk 4 ⟨905, 907, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_212 :
    ltS62_boxOk 4 ⟨907, 909, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_213 :
    ltS62_boxOk 4 ⟨909, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_214 :
    ltS62_boxOk 4 ⟨911, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_215 :
    ltS62_boxOk 4 ⟨913, 915, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_216 :
    ltS62_boxOk 4 ⟨915, 917, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_217 :
    ltS62_boxOk 4 ⟨917, 919, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_218 :
    ltS62_boxOk 4 ⟨919, 921, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_219 :
    ltS62_boxOk 4 ⟨921, 923, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_220 :
    ltS62_boxOk 4 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_221 :
    ltS62_boxOk 4 ⟨925, 927, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_222 :
    ltS62_boxOk 4 ⟨927, 929, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_223 :
    ltS62_boxOk 4 ⟨929, 931, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_224 :
    ltS62_boxOk 4 ⟨931, 933, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_225 :
    ltS62_boxOk 4 ⟨933, 935, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_226 :
    ltS62_boxOk 4 ⟨935, 937, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_227 :
    ltS62_boxOk 4 ⟨937, 939, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_228 :
    ltS62_boxOk 4 ⟨939, 941, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_229 :
    ltS62_boxOk 4 ⟨941, 943, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_230 :
    ltS62_boxOk 4 ⟨943, 945, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_231 :
    ltS62_boxOk 4 ⟨945, 947, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_232 :
    ltS62_boxOk 4 ⟨947, 949, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_233 :
    ltS62_boxOk 4 ⟨949, 951, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_234 :
    ltS62_boxOk 4 ⟨951, 953, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_235 :
    ltS62_boxOk 4 ⟨953, 954, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_236 :
    ltS62_boxOk 4 ⟨954, 955, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_237 :
    ltS62_boxOk 4 ⟨955, 956, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_238 :
    ltS62_boxOk 4 ⟨956, 957, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_239 :
    ltS62_boxOk 4 ⟨957, 958, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_240 :
    ltS62_boxOk 4 ⟨958, 959, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_241 :
    ltS62_boxOk 4 ⟨959, 960, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_242 :
    ltS62_boxOk 4 ⟨960, 961, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_243 :
    ltS62_boxOk 4 ⟨961, 962, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_244 :
    ltS62_boxOk 4 ⟨962, 963, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_245 :
    ltS62_boxOk 4 ⟨963, 964, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_246 :
    ltS62_boxOk 4 ⟨964, 965, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_247 :
    ltS62_boxOk 4 ⟨965, 966, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_248 :
    ltS62_boxOk 4 ⟨966, 967, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_249 :
    ltS62_boxOk 4 ⟨967, 968, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_250 :
    ltS62_boxOk 4 ⟨968, 969, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_251 :
    ltS62_boxOk 4 ⟨969, 970, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_252 :
    ltS62_boxOk 4 ⟨970, 971, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_253 :
    ltS62_boxOk 4 ⟨971, 972, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_254 :
    ltS62_boxOk 4 ⟨972, 973, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_255 :
    ltS62_boxOk 4 ⟨973, 974, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_256 :
    ltS62_boxOk 4 ⟨974, 975, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_257 :
    ltS62_boxOk 4 ⟨975, 976, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_258 :
    ltS62_boxOk 4 ⟨976, 977, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_259 :
    ltS62_boxOk 4 ⟨977, 978, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_260 :
    ltS62_boxOk 4 ⟨978, 979, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_261 :
    ltS62_boxOk 4 ⟨979, 980, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_262 :
    ltS62_boxOk 4 ⟨980, 981, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_263 :
    ltS62_boxOk 4 ⟨981, 982, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_264 :
    ltS62_boxOk 4 ⟨982, 983, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_265 :
    ltS62_boxOk 4 ⟨983, 984, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_266 :
    ltS62_boxOk 4 ⟨984, 985, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_267 :
    ltS62_boxOk 4 ⟨985, 986, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_268 :
    ltS62_boxOk 4 ⟨986, 987, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_269 :
    ltS62_boxOk 4 ⟨987, 988, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_270 :
    ltS62_boxOk 4 ⟨988, 989, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_271 :
    ltS62_boxOk 4 ⟨989, 990, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_272 :
    ltS62_boxOk 4 ⟨990, 991, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_273 :
    ltS62_boxOk 4 ⟨991, 992, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_274 :
    ltS62_boxOk 4 ⟨992, 993, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_275 :
    ltS62_boxOk 4 ⟨993, 995, 128, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_276 :
    ltS62_boxOk 4 ⟨995, 997, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_277 :
    ltS62_boxOk 4 ⟨997, 999, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_278 :
    ltS62_boxOk 4 ⟨999, 1001, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_279 :
    ltS62_boxOk 4 ⟨1001, 1003, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_280 :
    ltS62_boxOk 4 ⟨1003, 1005, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_281 :
    ltS62_boxOk 4 ⟨1005, 1007, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_282 :
    ltS62_boxOk 4 ⟨1007, 1009, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_283 :
    ltS62_boxOk 4 ⟨1009, 1011, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_284 :
    ltS62_boxOk 4 ⟨1011, 1013, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_285 :
    ltS62_boxOk 4 ⟨1013, 1015, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_286 :
    ltS62_boxOk 4 ⟨1015, 1017, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_287 :
    ltS62_boxOk 4 ⟨1017, 1019, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_288 :
    ltS62_boxOk 4 ⟨1019, 1021, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_289 :
    ltS62_boxOk 4 ⟨1021, 1023, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_290 :
    ltS62_boxOk 4 ⟨1023, 1025, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_291 :
    ltS62_boxOk 4 ⟨1025, 1027, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_292 :
    ltS62_boxOk 4 ⟨1027, 1029, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_293 :
    ltS62_boxOk 4 ⟨1029, 1031, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_294 :
    ltS62_boxOk 4 ⟨1031, 1033, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_295 :
    ltS62_boxOk 4 ⟨1033, 1035, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_296 :
    ltS62_boxOk 4 ⟨1035, 1037, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_297 :
    ltS62_boxOk 4 ⟨1037, 1039, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_298 :
    ltS62_boxOk 4 ⟨1039, 1041, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_299 :
    ltS62_boxOk 4 ⟨1041, 1043, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_300 :
    ltS62_boxOk 4 ⟨1043, 1045, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_301 :
    ltS62_boxOk 4 ⟨1045, 1047, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_302 :
    ltS62_boxOk 4 ⟨1047, 1049, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_303 :
    ltS62_boxOk 4 ⟨1049, 1051, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_304 :
    ltS62_boxOk 4 ⟨1051, 1053, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_305 :
    ltS62_boxOk 4 ⟨1053, 1057, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_306 :
    ltS62_boxOk 4 ⟨1057, 1061, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_307 :
    ltS62_boxOk 4 ⟨1061, 1065, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_308 :
    ltS62_boxOk 4 ⟨1065, 1069, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_309 :
    ltS62_boxOk 4 ⟨1069, 1073, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_310 :
    ltS62_boxOk 4 ⟨1073, 1077, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_311 :
    ltS62_boxOk 4 ⟨1077, 1081, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_312 :
    ltS62_boxOk 4 ⟨1081, 1085, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_313 :
    ltS62_boxOk 4 ⟨1085, 1089, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_314 :
    ltS62_boxOk 4 ⟨1089, 1093, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_315 :
    ltS62_boxOk 4 ⟨1093, 1097, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_316 :
    ltS62_boxOk 4 ⟨1097, 1101, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_317 :
    ltS62_boxOk 4 ⟨1101, 1105, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_318 :
    ltS62_boxOk 4 ⟨1105, 1109, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_319 :
    ltS62_boxOk 4 ⟨1109, 1113, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_320 :
    ltS62_boxOk 4 ⟨1113, 1117, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_321 :
    ltS62_boxOk 4 ⟨1117, 1121, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_322 :
    ltS62_boxOk 4 ⟨1121, 1125, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_323 :
    ltS62_boxOk 4 ⟨1125, 1129, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_324 :
    ltS62_boxOk 4 ⟨1129, 1133, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_325 :
    ltS62_boxOk 4 ⟨1133, 1137, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_326 :
    ltS62_boxOk 4 ⟨1137, 1141, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_327 :
    ltS62_boxOk 4 ⟨1141, 1145, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_328 :
    ltS62_boxOk 4 ⟨1145, 1149, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_329 :
    ltS62_boxOk 4 ⟨1149, 1153, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_330 :
    ltS62_boxOk 4 ⟨1153, 1161, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_331 :
    ltS62_boxOk 4 ⟨1161, 1169, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_332 :
    ltS62_boxOk 4 ⟨1169, 1177, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_333 :
    ltS62_boxOk 4 ⟨1177, 1185, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_334 :
    ltS62_boxOk 4 ⟨1185, 1193, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_335 :
    ltS62_boxOk 4 ⟨1193, 1201, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_336 :
    ltS62_boxOk 4 ⟨1201, 1209, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_337 :
    ltS62_boxOk 4 ⟨1209, 1217, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_338 :
    ltS62_boxOk 4 ⟨1217, 1225, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_339 :
    ltS62_boxOk 4 ⟨1225, 1233, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_340 :
    ltS62_boxOk 4 ⟨1233, 1241, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_341 :
    ltS62_boxOk 4 ⟨1241, 1249, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_342 :
    ltS62_boxOk 4 ⟨1249, 1257, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_343 :
    ltS62_boxOk 4 ⟨1257, 1265, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_344 :
    ltS62_boxOk 4 ⟨1265, 1273, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_345 :
    ltS62_boxOk 4 ⟨1273, 1281, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_346 :
    ltS62_boxOk 4 ⟨1281, 1289, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_347 :
    ltS62_boxOk 4 ⟨1289, 1297, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_348 :
    ltS62_boxOk 4 ⟨1297, 1305, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_349 :
    ltS62_boxOk 4 ⟨1305, 1313, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_350 :
    ltS62_boxOk 4 ⟨1313, 1321, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_351 :
    ltS62_boxOk 4 ⟨1321, 1329, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_352 :
    ltS62_boxOk 4 ⟨1329, 1345, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_353 :
    ltS62_boxOk 4 ⟨1345, 1361, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_354 :
    ltS62_boxOk 4 ⟨1361, 1377, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_355 :
    ltS62_boxOk 4 ⟨1377, 1393, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_356 :
    ltS62_boxOk 4 ⟨1393, 1409, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_357 :
    ltS62_boxOk 4 ⟨1409, 1425, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_358 :
    ltS62_boxOk 4 ⟨1425, 1441, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_359 :
    ltS62_boxOk 4 ⟨1441, 1457, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_360 :
    ltS62_boxOk 4 ⟨1457, 1473, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_361 :
    ltS62_boxOk 4 ⟨1473, 1489, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_362 :
    ltS62_boxOk 4 ⟨1489, 1505, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_363 :
    ltS62_boxOk 4 ⟨1505, 1521, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_364 :
    ltS62_boxOk 4 ⟨1521, 1537, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_365 :
    ltS62_boxOk 4 ⟨1537, 1553, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_366 :
    ltS62_boxOk 4 ⟨1553, 1569, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_367 :
    ltS62_boxOk 4 ⟨1569, 1585, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_368 :
    ltS62_boxOk 4 ⟨1585, 1601, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_369 :
    ltS62_boxOk 4 ⟨1601, 1617, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_370 :
    ltS62_boxOk 4 ⟨1617, 1633, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_371 :
    ltS62_boxOk 4 ⟨1633, 1665, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_372 :
    ltS62_boxOk 4 ⟨1665, 1697, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_373 :
    ltS62_boxOk 4 ⟨1697, 1729, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_374 :
    ltS62_boxOk 4 ⟨1729, 1761, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_375 :
    ltS62_boxOk 4 ⟨1761, 1793, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_376 :
    ltS62_boxOk 4 ⟨1793, 1825, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_377 :
    ltS62_boxOk 4 ⟨1825, 1857, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_378 :
    ltS62_boxOk 4 ⟨1857, 1889, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_379 :
    ltS62_boxOk 4 ⟨1889, 1921, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_380 :
    ltS62_boxOk 4 ⟨1921, 1953, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_381 :
    ltS62_boxOk 4 ⟨1953, 1985, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_382 :
    ltS62_boxOk 4 ⟨1985, 2017, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_383 :
    ltS62_boxOk 4 ⟨2017, 2049, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_384 :
    ltS62_boxOk 4 ⟨2049, 2081, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_385 :
    ltS62_boxOk 4 ⟨2081, 2113, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_386 :
    ltS62_boxOk 4 ⟨2113, 2145, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_387 :
    ltS62_boxOk 4 ⟨2145, 2177, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_388 :
    ltS62_boxOk 4 ⟨2177, 2241, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_389 :
    ltS62_boxOk 4 ⟨2241, 2305, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_390 :
    ltS62_boxOk 4 ⟨2305, 2369, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_391 :
    ltS62_boxOk 4 ⟨2369, 2433, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_392 :
    ltS62_boxOk 4 ⟨2433, 2497, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_393 :
    ltS62_boxOk 4 ⟨2497, 2561, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_394 :
    ltS62_boxOk 4 ⟨2561, 2625, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_395 :
    ltS62_boxOk 4 ⟨2625, 2689, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_396 :
    ltS62_boxOk 4 ⟨2689, 2753, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_397 :
    ltS62_boxOk 4 ⟨2753, 2817, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_398 :
    ltS62_boxOk 4 ⟨2817, 2881, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_399 :
    ltS62_boxOk 4 ⟨2881, 2945, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_400 :
    ltS62_boxOk 4 ⟨2945, 3009, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_401 :
    ltS62_boxOk 4 ⟨3009, 3073, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_402 :
    ltS62_boxOk 4 ⟨3073, 3137, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_403 :
    ltS62_boxOk 4 ⟨3137, 3265, 128, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_404 :
    ltS62_boxOk 4 ⟨3265, 3393, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_405 :
    ltS62_boxOk 4 ⟨3393, 3521, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_406 :
    ltS62_boxOk 4 ⟨3521, 3649, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_407 :
    ltS62_boxOk 4 ⟨3649, 3777, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_408 :
    ltS62_boxOk 4 ⟨3777, 3905, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_409 :
    ltS62_boxOk 4 ⟨3905, 4033, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_410 :
    ltS62_boxOk 4 ⟨4033, 4161, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_411 :
    ltS62_boxOk 4 ⟨4161, 4289, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_412 :
    ltS62_boxOk 4 ⟨4289, 4417, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_413 :
    ltS62_boxOk 4 ⟨4417, 4545, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_414 :
    ltS62_boxOk 4 ⟨4545, 4673, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_415 :
    ltS62_boxOk 4 ⟨4673, 4801, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_416 :
    ltS62_boxOk 4 ⟨4801, 4929, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_417 :
    ltS62_boxOk 4 ⟨4929, 5185, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_418 :
    ltS62_boxOk 4 ⟨5185, 5441, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_419 :
    ltS62_boxOk 4 ⟨5441, 5697, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_420 :
    ltS62_boxOk 4 ⟨5697, 5953, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_421 :
    ltS62_boxOk 4 ⟨5953, 6209, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_422 :
    ltS62_boxOk 4 ⟨6209, 6465, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_423 :
    ltS62_boxOk 4 ⟨6465, 6721, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_424 :
    ltS62_boxOk 4 ⟨6721, 6977, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_425 :
    ltS62_boxOk 4 ⟨6977, 7233, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_426 :
    ltS62_boxOk 4 ⟨14466, 14913, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_427 :
    ltS62_boxOk 4 ⟨14913, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp4_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      1358 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      5 1 (ltS62_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_59 <|
  hr
private theorem ltS62_sp4_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      725 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      1358 256 (ltS62_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_119 <|
  hr
private theorem ltS62_sp4_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      843 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      725 128 (ltS62_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_179 <|
  hr
private theorem ltS62_sp4_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      958 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      843 128 (ltS62_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_239 <|
  hr
private theorem ltS62_sp4_ok_s4 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      1043 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      958 128 (ltS62_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_299 <|
  hr
private theorem ltS62_sp4_ok_s5 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      1457 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      1043 128 (ltS62_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_359 <|
  hr
private theorem ltS62_sp4_ok_s6 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      5697 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      1457 128 (ltS62_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_419 <|
  hr
private theorem ltS62_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      5697 128 ltS62_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp4_427 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS62_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      4 60 1
      5 1 ltS62_sp4_boxes = true :=
  ltS62_sp4_ok_s0 <|
  ltS62_sp4_ok_s1 <|
  ltS62_sp4_ok_s2 <|
  ltS62_sp4_ok_s3 <|
  ltS62_sp4_ok_s4 <|
  ltS62_sp4_ok_s5 <|
  ltS62_sp4_ok_s6 <|
  ltS62_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
