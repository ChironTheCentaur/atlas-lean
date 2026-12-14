/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Core

/-!
# Mixed Even Chunk 2 for `[0.51735,0.5177]x[1.3988,1.399]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6r4c_04` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_04_ev4_0 :
    b6r4c_04_evBoxOk 4 ⟨1280, 1281, 256, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_1 :
    b6r4c_04_evBoxOk 4 ⟨1281, 1282, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_2 :
    b6r4c_04_evBoxOk 4 ⟨1282, 1283, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_3 :
    b6r4c_04_evBoxOk 4 ⟨1283, 1284, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_4 :
    b6r4c_04_evBoxOk 4 ⟨1284, 1285, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_5 :
    b6r4c_04_evBoxOk 4 ⟨1285, 1286, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_6 :
    b6r4c_04_evBoxOk 4 ⟨1286, 1287, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_7 :
    b6r4c_04_evBoxOk 4 ⟨1287, 1288, 256, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_8 :
    b6r4c_04_evBoxOk 4 ⟨1288, 1289, 256, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_9 :
    b6r4c_04_evBoxOk 4 ⟨1289, 1290, 256, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_10 :
    b6r4c_04_evBoxOk 4 ⟨1290, 1291, 256, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_11 :
    b6r4c_04_evBoxOk 4 ⟨1291, 1292, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_12 :
    b6r4c_04_evBoxOk 4 ⟨1292, 1293, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_13 :
    b6r4c_04_evBoxOk 4 ⟨1293, 1294, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_14 :
    b6r4c_04_evBoxOk 4 ⟨1294, 1295, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_15 :
    b6r4c_04_evBoxOk 4 ⟨1295, 1296, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_16 :
    b6r4c_04_evBoxOk 4 ⟨1296, 1297, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_17 :
    b6r4c_04_evBoxOk 4 ⟨1297, 1298, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_18 :
    b6r4c_04_evBoxOk 4 ⟨1298, 1299, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_19 :
    b6r4c_04_evBoxOk 4 ⟨1299, 1301, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_20 :
    b6r4c_04_evBoxOk 4 ⟨1301, 1303, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_21 :
    b6r4c_04_evBoxOk 4 ⟨1303, 1305, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_22 :
    b6r4c_04_evBoxOk 4 ⟨1305, 1307, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_23 :
    b6r4c_04_evBoxOk 4 ⟨1307, 1309, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_24 :
    b6r4c_04_evBoxOk 4 ⟨1309, 1311, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_25 :
    b6r4c_04_evBoxOk 4 ⟨1311, 1313, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_26 :
    b6r4c_04_evBoxOk 4 ⟨1313, 1315, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_27 :
    b6r4c_04_evBoxOk 4 ⟨1315, 1317, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_28 :
    b6r4c_04_evBoxOk 4 ⟨1317, 1321, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_29 :
    b6r4c_04_evBoxOk 4 ⟨1321, 1325, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_30 :
    b6r4c_04_evBoxOk 4 ⟨1325, 1329, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_31 :
    b6r4c_04_evBoxOk 4 ⟨1329, 1333, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_32 :
    b6r4c_04_evBoxOk 4 ⟨1333, 1337, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_33 :
    b6r4c_04_evBoxOk 4 ⟨1337, 1341, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_34 :
    b6r4c_04_evBoxOk 4 ⟨1341, 1345, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_35 :
    b6r4c_04_evBoxOk 4 ⟨1345, 1349, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_36 :
    b6r4c_04_evBoxOk 4 ⟨1349, 1353, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_37 :
    b6r4c_04_evBoxOk 4 ⟨1353, 1357, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_38 :
    b6r4c_04_evBoxOk 4 ⟨1357, 1361, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_39 :
    b6r4c_04_evBoxOk 4 ⟨1361, 1365, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_40 :
    b6r4c_04_evBoxOk 4 ⟨1365, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_41 :
    b6r4c_04_evBoxOk 4 ⟨1367, 1369, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_42 :
    b6r4c_04_evBoxOk 4 ⟨1369, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_43 :
    b6r4c_04_evBoxOk 4 ⟨1371, 1373, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_44 :
    b6r4c_04_evBoxOk 4 ⟨1373, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_45 :
    b6r4c_04_evBoxOk 4 ⟨1375, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_46 :
    b6r4c_04_evBoxOk 4 ⟨1377, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_47 :
    b6r4c_04_evBoxOk 4 ⟨1379, 1381, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_48 :
    b6r4c_04_evBoxOk 4 ⟨1381, 1383, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_49 :
    b6r4c_04_evBoxOk 4 ⟨1383, 1385, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_50 :
    b6r4c_04_evBoxOk 4 ⟨1385, 1387, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_51 :
    b6r4c_04_evBoxOk 4 ⟨1387, 1388, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_52 :
    b6r4c_04_evBoxOk 4 ⟨1388, 1389, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_53 :
    b6r4c_04_evBoxOk 4 ⟨1389, 1390, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_54 :
    b6r4c_04_evBoxOk 4 ⟨1390, 1391, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_55 :
    b6r4c_04_evBoxOk 4 ⟨1391, 1392, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_56 :
    b6r4c_04_evBoxOk 4 ⟨1392, 1393, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_57 :
    b6r4c_04_evBoxOk 4 ⟨1393, 1394, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_58 :
    b6r4c_04_evBoxOk 4 ⟨1394, 1395, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_59 :
    b6r4c_04_evBoxOk 4 ⟨1395, 1396, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_60 :
    b6r4c_04_evBoxOk 4 ⟨1396, 1397, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_61 :
    b6r4c_04_evBoxOk 4 ⟨1397, 1398, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_62 :
    b6r4c_04_evBoxOk 4 ⟨1398, 1399, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_63 :
    b6r4c_04_evBoxOk 4 ⟨1399, 1400, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_64 :
    b6r4c_04_evBoxOk 4 ⟨1400, 1401, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_65 :
    b6r4c_04_evBoxOk 4 ⟨1401, 1402, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_66 :
    b6r4c_04_evBoxOk 4 ⟨1402, 1403, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_67 :
    b6r4c_04_evBoxOk 4 ⟨1403, 1404, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_68 :
    b6r4c_04_evBoxOk 4 ⟨1404, 1405, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_69 :
    b6r4c_04_evBoxOk 4 ⟨1405, 1406, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_70 :
    b6r4c_04_evBoxOk 4 ⟨1406, 1407, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_71 :
    b6r4c_04_evBoxOk 4 ⟨1407, 1408, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_72 :
    b6r4c_04_evBoxOk 4 ⟨704, 705, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_73 :
    b6r4c_04_evBoxOk 4 ⟨705, 706, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_74 :
    b6r4c_04_evBoxOk 4 ⟨706, 707, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_75 :
    b6r4c_04_evBoxOk 4 ⟨707, 708, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_76 :
    b6r4c_04_evBoxOk 4 ⟨708, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_77 :
    b6r4c_04_evBoxOk 4 ⟨709, 710, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_78 :
    b6r4c_04_evBoxOk 4 ⟨710, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_79 :
    b6r4c_04_evBoxOk 4 ⟨711, 712, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_80 :
    b6r4c_04_evBoxOk 4 ⟨712, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_81 :
    b6r4c_04_evBoxOk 4 ⟨713, 714, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_82 :
    b6r4c_04_evBoxOk 4 ⟨714, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_83 :
    b6r4c_04_evBoxOk 4 ⟨715, 716, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_84 :
    b6r4c_04_evBoxOk 4 ⟨716, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_85 :
    b6r4c_04_evBoxOk 4 ⟨717, 719, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_86 :
    b6r4c_04_evBoxOk 4 ⟨719, 721, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_87 :
    b6r4c_04_evBoxOk 4 ⟨721, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_88 :
    b6r4c_04_evBoxOk 4 ⟨723, 725, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_89 :
    b6r4c_04_evBoxOk 4 ⟨725, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_90 :
    b6r4c_04_evBoxOk 4 ⟨727, 729, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_91 :
    b6r4c_04_evBoxOk 4 ⟨729, 731, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_92 :
    b6r4c_04_evBoxOk 4 ⟨731, 733, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_93 :
    b6r4c_04_evBoxOk 4 ⟨733, 735, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_94 :
    b6r4c_04_evBoxOk 4 ⟨735, 737, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_95 :
    b6r4c_04_evBoxOk 4 ⟨737, 739, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_96 :
    b6r4c_04_evBoxOk 4 ⟨739, 741, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_97 :
    b6r4c_04_evBoxOk 4 ⟨741, 743, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_98 :
    b6r4c_04_evBoxOk 4 ⟨743, 745, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_99 :
    b6r4c_04_evBoxOk 4 ⟨745, 747, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_100 :
    b6r4c_04_evBoxOk 4 ⟨747, 749, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_101 :
    b6r4c_04_evBoxOk 4 ⟨749, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_102 :
    b6r4c_04_evBoxOk 4 ⟨751, 753, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_103 :
    b6r4c_04_evBoxOk 4 ⟨753, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_104 :
    b6r4c_04_evBoxOk 4 ⟨755, 757, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_105 :
    b6r4c_04_evBoxOk 4 ⟨757, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_106 :
    b6r4c_04_evBoxOk 4 ⟨759, 761, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_107 :
    b6r4c_04_evBoxOk 4 ⟨761, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_108 :
    b6r4c_04_evBoxOk 4 ⟨763, 767, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_109 :
    b6r4c_04_evBoxOk 4 ⟨767, 771, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_110 :
    b6r4c_04_evBoxOk 4 ⟨771, 775, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_111 :
    b6r4c_04_evBoxOk 4 ⟨775, 779, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_112 :
    b6r4c_04_evBoxOk 4 ⟨779, 783, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_113 :
    b6r4c_04_evBoxOk 4 ⟨783, 787, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_114 :
    b6r4c_04_evBoxOk 4 ⟨787, 791, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_115 :
    b6r4c_04_evBoxOk 4 ⟨791, 795, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_116 :
    b6r4c_04_evBoxOk 4 ⟨795, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_117 :
    b6r4c_04_evBoxOk 4 ⟨799, 803, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_118 :
    b6r4c_04_evBoxOk 4 ⟨803, 807, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_119 :
    b6r4c_04_evBoxOk 4 ⟨807, 811, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_120 :
    b6r4c_04_evBoxOk 4 ⟨811, 815, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_121 :
    b6r4c_04_evBoxOk 4 ⟨815, 819, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_122 :
    b6r4c_04_evBoxOk 4 ⟨819, 823, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_123 :
    b6r4c_04_evBoxOk 4 ⟨823, 827, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_124 :
    b6r4c_04_evBoxOk 4 ⟨827, 831, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_125 :
    b6r4c_04_evBoxOk 4 ⟨831, 835, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_126 :
    b6r4c_04_evBoxOk 4 ⟨835, 839, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_127 :
    b6r4c_04_evBoxOk 4 ⟨839, 843, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_128 :
    b6r4c_04_evBoxOk 4 ⟨843, 847, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_129 :
    b6r4c_04_evBoxOk 4 ⟨847, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_130 :
    b6r4c_04_evBoxOk 4 ⟨851, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_131 :
    b6r4c_04_evBoxOk 4 ⟨855, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_132 :
    b6r4c_04_evBoxOk 4 ⟨859, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_133 :
    b6r4c_04_evBoxOk 4 ⟨863, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_134 :
    b6r4c_04_evBoxOk 4 ⟨867, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_135 :
    b6r4c_04_evBoxOk 4 ⟨871, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_136 :
    b6r4c_04_evBoxOk 4 ⟨875, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_137 :
    b6r4c_04_evBoxOk 4 ⟨879, 883, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_138 :
    b6r4c_04_evBoxOk 4 ⟨883, 885, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_139 :
    b6r4c_04_evBoxOk 4 ⟨885, 887, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_140 :
    b6r4c_04_evBoxOk 4 ⟨887, 889, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_141 :
    b6r4c_04_evBoxOk 4 ⟨889, 891, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_142 :
    b6r4c_04_evBoxOk 4 ⟨891, 893, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_143 :
    b6r4c_04_evBoxOk 4 ⟨893, 895, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_144 :
    b6r4c_04_evBoxOk 4 ⟨895, 897, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_145 :
    b6r4c_04_evBoxOk 4 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_146 :
    b6r4c_04_evBoxOk 4 ⟨899, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_147 :
    b6r4c_04_evBoxOk 4 ⟨901, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_148 :
    b6r4c_04_evBoxOk 4 ⟨903, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_149 :
    b6r4c_04_evBoxOk 4 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_150 :
    b6r4c_04_evBoxOk 4 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_151 :
    b6r4c_04_evBoxOk 4 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_152 :
    b6r4c_04_evBoxOk 4 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_153 :
    b6r4c_04_evBoxOk 4 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_154 :
    b6r4c_04_evBoxOk 4 ⟨915, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_155 :
    b6r4c_04_evBoxOk 4 ⟨917, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_156 :
    b6r4c_04_evBoxOk 4 ⟨919, 921, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_157 :
    b6r4c_04_evBoxOk 4 ⟨921, 922, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_158 :
    b6r4c_04_evBoxOk 4 ⟨922, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_159 :
    b6r4c_04_evBoxOk 4 ⟨923, 924, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_160 :
    b6r4c_04_evBoxOk 4 ⟨924, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_161 :
    b6r4c_04_evBoxOk 4 ⟨925, 926, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_162 :
    b6r4c_04_evBoxOk 4 ⟨926, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_163 :
    b6r4c_04_evBoxOk 4 ⟨927, 928, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_164 :
    b6r4c_04_evBoxOk 4 ⟨928, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_165 :
    b6r4c_04_evBoxOk 4 ⟨929, 930, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_166 :
    b6r4c_04_evBoxOk 4 ⟨930, 931, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_167 :
    b6r4c_04_evBoxOk 4 ⟨931, 932, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_168 :
    b6r4c_04_evBoxOk 4 ⟨932, 933, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_169 :
    b6r4c_04_evBoxOk 4 ⟨1866, 1867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_170 :
    b6r4c_04_evBoxOk 4 ⟨1867, 1868, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_171 :
    b6r4c_04_evBoxOk 4 ⟨1868, 1869, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_172 :
    b6r4c_04_evBoxOk 4 ⟨1869, 1870, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_173 :
    b6r4c_04_evBoxOk 4 ⟨1870, 1871, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_174 :
    b6r4c_04_evBoxOk 4 ⟨1871, 1872, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_175 :
    b6r4c_04_evBoxOk 4 ⟨1872, 1873, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_176 :
    b6r4c_04_evBoxOk 4 ⟨1873, 1874, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_177 :
    b6r4c_04_evBoxOk 4 ⟨1874, 1875, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_178 :
    b6r4c_04_evBoxOk 4 ⟨1875, 1876, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_179 :
    b6r4c_04_evBoxOk 4 ⟨1876, 1877, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_180 :
    b6r4c_04_evBoxOk 4 ⟨1877, 1878, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_181 :
    b6r4c_04_evBoxOk 4 ⟨1878, 1879, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_182 :
    b6r4c_04_evBoxOk 4 ⟨1879, 1880, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_183 :
    b6r4c_04_evBoxOk 4 ⟨1880, 1881, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_184 :
    b6r4c_04_evBoxOk 4 ⟨1881, 1882, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_185 :
    b6r4c_04_evBoxOk 4 ⟨1882, 1883, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_186 :
    b6r4c_04_evBoxOk 4 ⟨1883, 1884, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_187 :
    b6r4c_04_evBoxOk 4 ⟨1884, 1885, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_188 :
    b6r4c_04_evBoxOk 4 ⟨1885, 1886, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_189 :
    b6r4c_04_evBoxOk 4 ⟨1886, 1887, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_190 :
    b6r4c_04_evBoxOk 4 ⟨1887, 1888, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_191 :
    b6r4c_04_evBoxOk 4 ⟨1888, 1889, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_192 :
    b6r4c_04_evBoxOk 4 ⟨1889, 1890, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_193 :
    b6r4c_04_evBoxOk 4 ⟨1890, 1891, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_194 :
    b6r4c_04_evBoxOk 4 ⟨1891, 1892, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_195 :
    b6r4c_04_evBoxOk 4 ⟨1892, 1893, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_196 :
    b6r4c_04_evBoxOk 4 ⟨1893, 1894, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_197 :
    b6r4c_04_evBoxOk 4 ⟨1894, 1895, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_198 :
    b6r4c_04_evBoxOk 4 ⟨1895, 1896, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_199 :
    b6r4c_04_evBoxOk 4 ⟨1896, 1897, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_200 :
    b6r4c_04_evBoxOk 4 ⟨1897, 1898, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_201 :
    b6r4c_04_evBoxOk 4 ⟨949, 950, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_202 :
    b6r4c_04_evBoxOk 4 ⟨950, 951, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_203 :
    b6r4c_04_evBoxOk 4 ⟨951, 952, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_204 :
    b6r4c_04_evBoxOk 4 ⟨952, 953, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_205 :
    b6r4c_04_evBoxOk 4 ⟨953, 954, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_206 :
    b6r4c_04_evBoxOk 4 ⟨954, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_207 :
    b6r4c_04_evBoxOk 4 ⟨955, 956, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_208 :
    b6r4c_04_evBoxOk 4 ⟨956, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_209 :
    b6r4c_04_evBoxOk 4 ⟨957, 958, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_210 :
    b6r4c_04_evBoxOk 4 ⟨958, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_211 :
    b6r4c_04_evBoxOk 4 ⟨959, 960, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_212 :
    b6r4c_04_evBoxOk 4 ⟨960, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_213 :
    b6r4c_04_evBoxOk 4 ⟨961, 962, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_214 :
    b6r4c_04_evBoxOk 4 ⟨962, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_215 :
    b6r4c_04_evBoxOk 4 ⟨963, 964, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_216 :
    b6r4c_04_evBoxOk 4 ⟨964, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_217 :
    b6r4c_04_evBoxOk 4 ⟨965, 966, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_218 :
    b6r4c_04_evBoxOk 4 ⟨966, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_219 :
    b6r4c_04_evBoxOk 4 ⟨967, 968, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_220 :
    b6r4c_04_evBoxOk 4 ⟨968, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_221 :
    b6r4c_04_evBoxOk 4 ⟨969, 970, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_222 :
    b6r4c_04_evBoxOk 4 ⟨970, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_223 :
    b6r4c_04_evBoxOk 4 ⟨971, 972, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_224 :
    b6r4c_04_evBoxOk 4 ⟨972, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_225 :
    b6r4c_04_evBoxOk 4 ⟨973, 974, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_226 :
    b6r4c_04_evBoxOk 4 ⟨974, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_227 :
    b6r4c_04_evBoxOk 4 ⟨975, 976, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_228 :
    b6r4c_04_evBoxOk 4 ⟨976, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_229 :
    b6r4c_04_evBoxOk 4 ⟨977, 978, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_230 :
    b6r4c_04_evBoxOk 4 ⟨978, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_231 :
    b6r4c_04_evBoxOk 4 ⟨979, 980, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_232 :
    b6r4c_04_evBoxOk 4 ⟨980, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_233 :
    b6r4c_04_evBoxOk 4 ⟨981, 982, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_234 :
    b6r4c_04_evBoxOk 4 ⟨982, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_235 :
    b6r4c_04_evBoxOk 4 ⟨983, 984, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_236 :
    b6r4c_04_evBoxOk 4 ⟨984, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_237 :
    b6r4c_04_evBoxOk 4 ⟨985, 986, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_238 :
    b6r4c_04_evBoxOk 4 ⟨986, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_239 :
    b6r4c_04_evBoxOk 4 ⟨987, 988, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_240 :
    b6r4c_04_evBoxOk 4 ⟨988, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_241 :
    b6r4c_04_evBoxOk 4 ⟨989, 990, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_242 :
    b6r4c_04_evBoxOk 4 ⟨990, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_243 :
    b6r4c_04_evBoxOk 4 ⟨991, 992, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_244 :
    b6r4c_04_evBoxOk 4 ⟨992, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_245 :
    b6r4c_04_evBoxOk 4 ⟨993, 994, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_246 :
    b6r4c_04_evBoxOk 4 ⟨994, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_247 :
    b6r4c_04_evBoxOk 4 ⟨995, 996, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_248 :
    b6r4c_04_evBoxOk 4 ⟨996, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_249 :
    b6r4c_04_evBoxOk 4 ⟨997, 998, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_250 :
    b6r4c_04_evBoxOk 4 ⟨998, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_251 :
    b6r4c_04_evBoxOk 4 ⟨999, 1000, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_252 :
    b6r4c_04_evBoxOk 4 ⟨1000, 1001, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_253 :
    b6r4c_04_evBoxOk 4 ⟨1001, 1002, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_254 :
    b6r4c_04_evBoxOk 4 ⟨1002, 1003, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_255 :
    b6r4c_04_evBoxOk 4 ⟨1003, 1004, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_256 :
    b6r4c_04_evBoxOk 4 ⟨1004, 1005, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_257 :
    b6r4c_04_evBoxOk 4 ⟨1005, 1006, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_258 :
    b6r4c_04_evBoxOk 4 ⟨1006, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_259 :
    b6r4c_04_evBoxOk 4 ⟨1007, 1008, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_260 :
    b6r4c_04_evBoxOk 4 ⟨1008, 1009, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_261 :
    b6r4c_04_evBoxOk 4 ⟨1009, 1010, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_262 :
    b6r4c_04_evBoxOk 4 ⟨1010, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_263 :
    b6r4c_04_evBoxOk 4 ⟨1011, 1012, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_264 :
    b6r4c_04_evBoxOk 4 ⟨1012, 1013, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_265 :
    b6r4c_04_evBoxOk 4 ⟨1013, 1014, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_266 :
    b6r4c_04_evBoxOk 4 ⟨1014, 1015, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_267 :
    b6r4c_04_evBoxOk 4 ⟨1015, 1016, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_268 :
    b6r4c_04_evBoxOk 4 ⟨1016, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_269 :
    b6r4c_04_evBoxOk 4 ⟨1017, 1018, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_270 :
    b6r4c_04_evBoxOk 4 ⟨1018, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_271 :
    b6r4c_04_evBoxOk 4 ⟨1019, 1020, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_272 :
    b6r4c_04_evBoxOk 4 ⟨1020, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_273 :
    b6r4c_04_evBoxOk 4 ⟨1021, 1022, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_274 :
    b6r4c_04_evBoxOk 4 ⟨1022, 1023, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_275 :
    b6r4c_04_evBoxOk 4 ⟨1023, 1024, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_276 :
    b6r4c_04_evBoxOk 4 ⟨1024, 1025, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_277 :
    b6r4c_04_evBoxOk 4 ⟨1025, 1026, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_278 :
    b6r4c_04_evBoxOk 4 ⟨1026, 1027, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_279 :
    b6r4c_04_evBoxOk 4 ⟨1027, 1028, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_280 :
    b6r4c_04_evBoxOk 4 ⟨1028, 1029, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_281 :
    b6r4c_04_evBoxOk 4 ⟨1029, 1030, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_282 :
    b6r4c_04_evBoxOk 4 ⟨1030, 1031, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_283 :
    b6r4c_04_evBoxOk 4 ⟨1031, 1032, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_284 :
    b6r4c_04_evBoxOk 4 ⟨1032, 1033, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_285 :
    b6r4c_04_evBoxOk 4 ⟨1033, 1034, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_286 :
    b6r4c_04_evBoxOk 4 ⟨1034, 1035, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_287 :
    b6r4c_04_evBoxOk 4 ⟨1035, 1036, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_288 :
    b6r4c_04_evBoxOk 4 ⟨1036, 1037, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_289 :
    b6r4c_04_evBoxOk 4 ⟨1037, 1038, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_290 :
    b6r4c_04_evBoxOk 4 ⟨1038, 1039, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_291 :
    b6r4c_04_evBoxOk 4 ⟨1039, 1040, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_292 :
    b6r4c_04_evBoxOk 4 ⟨1040, 1041, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_293 :
    b6r4c_04_evBoxOk 4 ⟨1041, 1042, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_294 :
    b6r4c_04_evBoxOk 4 ⟨1042, 1043, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_295 :
    b6r4c_04_evBoxOk 4 ⟨1043, 1044, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_296 :
    b6r4c_04_evBoxOk 4 ⟨1044, 1045, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_297 :
    b6r4c_04_evBoxOk 4 ⟨1045, 1046, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_298 :
    b6r4c_04_evBoxOk 4 ⟨1046, 1047, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_299 :
    b6r4c_04_evBoxOk 4 ⟨1047, 1048, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_300 :
    b6r4c_04_evBoxOk 4 ⟨1048, 1049, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_301 :
    b6r4c_04_evBoxOk 4 ⟨1049, 1050, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_302 :
    b6r4c_04_evBoxOk 4 ⟨1050, 1051, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_303 :
    b6r4c_04_evBoxOk 4 ⟨1051, 1052, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_304 :
    b6r4c_04_evBoxOk 4 ⟨1052, 1053, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_305 :
    b6r4c_04_evBoxOk 4 ⟨1053, 1054, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_306 :
    b6r4c_04_evBoxOk 4 ⟨1054, 1055, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_307 :
    b6r4c_04_evBoxOk 4 ⟨1055, 1056, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_308 :
    b6r4c_04_evBoxOk 4 ⟨1056, 1057, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_309 :
    b6r4c_04_evBoxOk 4 ⟨1057, 1058, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_310 :
    b6r4c_04_evBoxOk 4 ⟨1058, 1059, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_311 :
    b6r4c_04_evBoxOk 4 ⟨1059, 1060, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_312 :
    b6r4c_04_evBoxOk 4 ⟨1060, 1061, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_313 :
    b6r4c_04_evBoxOk 4 ⟨1061, 1062, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_314 :
    b6r4c_04_evBoxOk 4 ⟨1062, 1063, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_315 :
    b6r4c_04_evBoxOk 4 ⟨1063, 1064, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_316 :
    b6r4c_04_evBoxOk 4 ⟨1064, 1065, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_317 :
    b6r4c_04_evBoxOk 4 ⟨1065, 1066, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_318 :
    b6r4c_04_evBoxOk 4 ⟨1066, 1067, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_319 :
    b6r4c_04_evBoxOk 4 ⟨1067, 1068, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_320 :
    b6r4c_04_evBoxOk 4 ⟨1068, 1069, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_321 :
    b6r4c_04_evBoxOk 4 ⟨1069, 1070, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_322 :
    b6r4c_04_evBoxOk 4 ⟨1070, 1071, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_323 :
    b6r4c_04_evBoxOk 4 ⟨1071, 1072, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_324 :
    b6r4c_04_evBoxOk 4 ⟨1072, 1073, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_325 :
    b6r4c_04_evBoxOk 4 ⟨1073, 1074, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_326 :
    b6r4c_04_evBoxOk 4 ⟨1074, 1075, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_327 :
    b6r4c_04_evBoxOk 4 ⟨1075, 1076, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_328 :
    b6r4c_04_evBoxOk 4 ⟨1076, 1077, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_329 :
    b6r4c_04_evBoxOk 4 ⟨1077, 1078, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_330 :
    b6r4c_04_evBoxOk 4 ⟨1078, 1079, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_331 :
    b6r4c_04_evBoxOk 4 ⟨1079, 1080, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_332 :
    b6r4c_04_evBoxOk 4 ⟨1080, 1081, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_333 :
    b6r4c_04_evBoxOk 4 ⟨1081, 1082, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_334 :
    b6r4c_04_evBoxOk 4 ⟨1082, 1083, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_335 :
    b6r4c_04_evBoxOk 4 ⟨1083, 1085, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_336 :
    b6r4c_04_evBoxOk 4 ⟨1085, 1087, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_337 :
    b6r4c_04_evBoxOk 4 ⟨1087, 1089, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_338 :
    b6r4c_04_evBoxOk 4 ⟨1089, 1091, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_339 :
    b6r4c_04_evBoxOk 4 ⟨1091, 1093, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_340 :
    b6r4c_04_evBoxOk 4 ⟨1093, 1095, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_341 :
    b6r4c_04_evBoxOk 4 ⟨1095, 1097, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_342 :
    b6r4c_04_evBoxOk 4 ⟨1097, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_343 :
    b6r4c_04_evBoxOk 4 ⟨1099, 1101, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_344 :
    b6r4c_04_evBoxOk 4 ⟨1101, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_345 :
    b6r4c_04_evBoxOk 4 ⟨1103, 1105, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_346 :
    b6r4c_04_evBoxOk 4 ⟨1105, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_347 :
    b6r4c_04_evBoxOk 4 ⟨1107, 1109, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_348 :
    b6r4c_04_evBoxOk 4 ⟨1109, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_349 :
    b6r4c_04_evBoxOk 4 ⟨1111, 1113, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_350 :
    b6r4c_04_evBoxOk 4 ⟨1113, 1115, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_351 :
    b6r4c_04_evBoxOk 4 ⟨1115, 1117, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_352 :
    b6r4c_04_evBoxOk 4 ⟨1117, 1119, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_353 :
    b6r4c_04_evBoxOk 4 ⟨1119, 1121, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_354 :
    b6r4c_04_evBoxOk 4 ⟨1121, 1123, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_355 :
    b6r4c_04_evBoxOk 4 ⟨1123, 1125, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_356 :
    b6r4c_04_evBoxOk 4 ⟨1125, 1127, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_357 :
    b6r4c_04_evBoxOk 4 ⟨1127, 1129, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_358 :
    b6r4c_04_evBoxOk 4 ⟨1129, 1131, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_359 :
    b6r4c_04_evBoxOk 4 ⟨1131, 1133, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_360 :
    b6r4c_04_evBoxOk 4 ⟨1133, 1135, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_361 :
    b6r4c_04_evBoxOk 4 ⟨1135, 1137, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_362 :
    b6r4c_04_evBoxOk 4 ⟨1137, 1139, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_363 :
    b6r4c_04_evBoxOk 4 ⟨1139, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_364 :
    b6r4c_04_evBoxOk 4 ⟨1141, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_365 :
    b6r4c_04_evBoxOk 4 ⟨1143, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_366 :
    b6r4c_04_evBoxOk 4 ⟨1145, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_367 :
    b6r4c_04_evBoxOk 4 ⟨1147, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_368 :
    b6r4c_04_evBoxOk 4 ⟨1149, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_369 :
    b6r4c_04_evBoxOk 4 ⟨1151, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_370 :
    b6r4c_04_evBoxOk 4 ⟨1153, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_371 :
    b6r4c_04_evBoxOk 4 ⟨1155, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_372 :
    b6r4c_04_evBoxOk 4 ⟨1157, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_373 :
    b6r4c_04_evBoxOk 4 ⟨1159, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_374 :
    b6r4c_04_evBoxOk 4 ⟨1161, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_375 :
    b6r4c_04_evBoxOk 4 ⟨1163, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_376 :
    b6r4c_04_evBoxOk 4 ⟨1165, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_377 :
    b6r4c_04_evBoxOk 4 ⟨1167, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_378 :
    b6r4c_04_evBoxOk 4 ⟨1169, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_379 :
    b6r4c_04_evBoxOk 4 ⟨1171, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_380 :
    b6r4c_04_evBoxOk 4 ⟨1173, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_381 :
    b6r4c_04_evBoxOk 4 ⟨1175, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_382 :
    b6r4c_04_evBoxOk 4 ⟨1177, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_383 :
    b6r4c_04_evBoxOk 4 ⟨1179, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_384 :
    b6r4c_04_evBoxOk 4 ⟨1181, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_385 :
    b6r4c_04_evBoxOk 4 ⟨1183, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_386 :
    b6r4c_04_evBoxOk 4 ⟨1185, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_387 :
    b6r4c_04_evBoxOk 4 ⟨1187, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_388 :
    b6r4c_04_evBoxOk 4 ⟨1189, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_389 :
    b6r4c_04_evBoxOk 4 ⟨1191, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_390 :
    b6r4c_04_evBoxOk 4 ⟨1193, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_391 :
    b6r4c_04_evBoxOk 4 ⟨1195, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_392 :
    b6r4c_04_evBoxOk 4 ⟨1197, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_393 :
    b6r4c_04_evBoxOk 4 ⟨1199, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_394 :
    b6r4c_04_evBoxOk 4 ⟨1201, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_395 :
    b6r4c_04_evBoxOk 4 ⟨1203, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_396 :
    b6r4c_04_evBoxOk 4 ⟨1205, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_397 :
    b6r4c_04_evBoxOk 4 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_398 :
    b6r4c_04_evBoxOk 4 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_399 :
    b6r4c_04_evBoxOk 4 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_400 :
    b6r4c_04_evBoxOk 4 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_401 :
    b6r4c_04_evBoxOk 4 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_402 :
    b6r4c_04_evBoxOk 4 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_403 :
    b6r4c_04_evBoxOk 4 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_404 :
    b6r4c_04_evBoxOk 4 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_405 :
    b6r4c_04_evBoxOk 4 ⟨1223, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_406 :
    b6r4c_04_evBoxOk 4 ⟨1225, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_407 :
    b6r4c_04_evBoxOk 4 ⟨1227, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_408 :
    b6r4c_04_evBoxOk 4 ⟨1229, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_409 :
    b6r4c_04_evBoxOk 4 ⟨1231, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_410 :
    b6r4c_04_evBoxOk 4 ⟨1233, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_411 :
    b6r4c_04_evBoxOk 4 ⟨1235, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_412 :
    b6r4c_04_evBoxOk 4 ⟨1237, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_413 :
    b6r4c_04_evBoxOk 4 ⟨1239, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_414 :
    b6r4c_04_evBoxOk 4 ⟨1241, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_415 :
    b6r4c_04_evBoxOk 4 ⟨1243, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_416 :
    b6r4c_04_evBoxOk 4 ⟨1245, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_417 :
    b6r4c_04_evBoxOk 4 ⟨1247, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_418 :
    b6r4c_04_evBoxOk 4 ⟨1249, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_419 :
    b6r4c_04_evBoxOk 4 ⟨1251, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_420 :
    b6r4c_04_evBoxOk 4 ⟨1253, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_421 :
    b6r4c_04_evBoxOk 4 ⟨1255, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_422 :
    b6r4c_04_evBoxOk 4 ⟨1257, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_423 :
    b6r4c_04_evBoxOk 4 ⟨1259, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_424 :
    b6r4c_04_evBoxOk 4 ⟨1261, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_425 :
    b6r4c_04_evBoxOk 4 ⟨1263, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_426 :
    b6r4c_04_evBoxOk 4 ⟨1265, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_427 :
    b6r4c_04_evBoxOk 4 ⟨1267, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_428 :
    b6r4c_04_evBoxOk 4 ⟨1269, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_429 :
    b6r4c_04_evBoxOk 4 ⟨1271, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_430 :
    b6r4c_04_evBoxOk 4 ⟨1273, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_431 :
    b6r4c_04_evBoxOk 4 ⟨1275, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_432 :
    b6r4c_04_evBoxOk 4 ⟨1277, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_433 :
    b6r4c_04_evBoxOk 4 ⟨1279, 1281, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_434 :
    b6r4c_04_evBoxOk 4 ⟨1281, 1283, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_435 :
    b6r4c_04_evBoxOk 4 ⟨1283, 1285, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_436 :
    b6r4c_04_evBoxOk 4 ⟨1285, 1287, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_437 :
    b6r4c_04_evBoxOk 4 ⟨1287, 1288, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_438 :
    b6r4c_04_evBoxOk 4 ⟨1288, 1289, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_439 :
    b6r4c_04_evBoxOk 4 ⟨1289, 1290, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_440 :
    b6r4c_04_evBoxOk 4 ⟨1290, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_441 :
    b6r4c_04_evBoxOk 4 ⟨1291, 1292, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_442 :
    b6r4c_04_evBoxOk 4 ⟨1292, 1293, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_443 :
    b6r4c_04_evBoxOk 4 ⟨1293, 1294, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_444 :
    b6r4c_04_evBoxOk 4 ⟨1294, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_445 :
    b6r4c_04_evBoxOk 4 ⟨1295, 1296, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_446 :
    b6r4c_04_evBoxOk 4 ⟨1296, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_447 :
    b6r4c_04_evBoxOk 4 ⟨1297, 1298, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_448 :
    b6r4c_04_evBoxOk 4 ⟨1298, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_449 :
    b6r4c_04_evBoxOk 4 ⟨1299, 1300, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_450 :
    b6r4c_04_evBoxOk 4 ⟨1300, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_451 :
    b6r4c_04_evBoxOk 4 ⟨1301, 1302, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_452 :
    b6r4c_04_evBoxOk 4 ⟨1302, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_453 :
    b6r4c_04_evBoxOk 4 ⟨1303, 1304, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_454 :
    b6r4c_04_evBoxOk 4 ⟨1304, 1305, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_455 :
    b6r4c_04_evBoxOk 4 ⟨1305, 1306, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_456 :
    b6r4c_04_evBoxOk 4 ⟨1306, 1307, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_457 :
    b6r4c_04_evBoxOk 4 ⟨1307, 1308, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_458 :
    b6r4c_04_evBoxOk 4 ⟨1308, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_459 :
    b6r4c_04_evBoxOk 4 ⟨1309, 1310, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_460 :
    b6r4c_04_evBoxOk 4 ⟨1310, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_461 :
    b6r4c_04_evBoxOk 4 ⟨1311, 1312, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_462 :
    b6r4c_04_evBoxOk 4 ⟨1312, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_463 :
    b6r4c_04_evBoxOk 4 ⟨1313, 1314, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_464 :
    b6r4c_04_evBoxOk 4 ⟨1314, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_465 :
    b6r4c_04_evBoxOk 4 ⟨1315, 1316, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_466 :
    b6r4c_04_evBoxOk 4 ⟨1316, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_467 :
    b6r4c_04_evBoxOk 4 ⟨1317, 1318, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_468 :
    b6r4c_04_evBoxOk 4 ⟨1318, 1319, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_469 :
    b6r4c_04_evBoxOk 4 ⟨1319, 1320, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_470 :
    b6r4c_04_evBoxOk 4 ⟨1320, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_471 :
    b6r4c_04_evBoxOk 4 ⟨1321, 1322, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_472 :
    b6r4c_04_evBoxOk 4 ⟨1322, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_473 :
    b6r4c_04_evBoxOk 4 ⟨1323, 1324, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_474 :
    b6r4c_04_evBoxOk 4 ⟨1324, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_475 :
    b6r4c_04_evBoxOk 4 ⟨1325, 1326, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_476 :
    b6r4c_04_evBoxOk 4 ⟨1326, 1327, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_477 :
    b6r4c_04_evBoxOk 4 ⟨1327, 1328, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_478 :
    b6r4c_04_evBoxOk 4 ⟨1328, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_479 :
    b6r4c_04_evBoxOk 4 ⟨1329, 1330, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_480 :
    b6r4c_04_evBoxOk 4 ⟨1330, 1331, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_481 :
    b6r4c_04_evBoxOk 4 ⟨1331, 1332, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_482 :
    b6r4c_04_evBoxOk 4 ⟨1332, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_483 :
    b6r4c_04_evBoxOk 4 ⟨1333, 1335, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_484 :
    b6r4c_04_evBoxOk 4 ⟨1335, 1337, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_485 :
    b6r4c_04_evBoxOk 4 ⟨1337, 1339, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_486 :
    b6r4c_04_evBoxOk 4 ⟨1339, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_487 :
    b6r4c_04_evBoxOk 4 ⟨1341, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_488 :
    b6r4c_04_evBoxOk 4 ⟨1343, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_489 :
    b6r4c_04_evBoxOk 4 ⟨1345, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_490 :
    b6r4c_04_evBoxOk 4 ⟨1347, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_491 :
    b6r4c_04_evBoxOk 4 ⟨1349, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_492 :
    b6r4c_04_evBoxOk 4 ⟨1351, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_493 :
    b6r4c_04_evBoxOk 4 ⟨1353, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_494 :
    b6r4c_04_evBoxOk 4 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_495 :
    b6r4c_04_evBoxOk 4 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_496 :
    b6r4c_04_evBoxOk 4 ⟨1359, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_497 :
    b6r4c_04_evBoxOk 4 ⟨1361, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_498 :
    b6r4c_04_evBoxOk 4 ⟨1363, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_499 :
    b6r4c_04_evBoxOk 4 ⟨1365, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_500 :
    b6r4c_04_evBoxOk 4 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_501 :
    b6r4c_04_evBoxOk 4 ⟨1369, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_502 :
    b6r4c_04_evBoxOk 4 ⟨1371, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_503 :
    b6r4c_04_evBoxOk 4 ⟨1373, 1377, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_504 :
    b6r4c_04_evBoxOk 4 ⟨1377, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_505 :
    b6r4c_04_evBoxOk 4 ⟨1381, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_506 :
    b6r4c_04_evBoxOk 4 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_507 :
    b6r4c_04_evBoxOk 4 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_508 :
    b6r4c_04_evBoxOk 4 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_509 :
    b6r4c_04_evBoxOk 4 ⟨1397, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_510 :
    b6r4c_04_evBoxOk 4 ⟨1401, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_511 :
    b6r4c_04_evBoxOk 4 ⟨1405, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_512 :
    b6r4c_04_evBoxOk 4 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_513 :
    b6r4c_04_evBoxOk 4 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_514 :
    b6r4c_04_evBoxOk 4 ⟨1417, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_515 :
    b6r4c_04_evBoxOk 4 ⟨1421, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_516 :
    b6r4c_04_evBoxOk 4 ⟨1425, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_517 :
    b6r4c_04_evBoxOk 4 ⟨1429, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_518 :
    b6r4c_04_evBoxOk 4 ⟨1433, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_519 :
    b6r4c_04_evBoxOk 4 ⟨1437, 1441, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_520 :
    b6r4c_04_evBoxOk 4 ⟨1441, 1445, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_521 :
    b6r4c_04_evBoxOk 4 ⟨1445, 1449, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_522 :
    b6r4c_04_evBoxOk 4 ⟨1449, 1453, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_523 :
    b6r4c_04_evBoxOk 4 ⟨1453, 1461, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_524 :
    b6r4c_04_evBoxOk 4 ⟨1461, 1469, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_525 :
    b6r4c_04_evBoxOk 4 ⟨1469, 1477, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_526 :
    b6r4c_04_evBoxOk 4 ⟨1477, 1485, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_527 :
    b6r4c_04_evBoxOk 4 ⟨1485, 1493, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_528 :
    b6r4c_04_evBoxOk 4 ⟨1493, 1501, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_529 :
    b6r4c_04_evBoxOk 4 ⟨1501, 1509, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_530 :
    b6r4c_04_evBoxOk 4 ⟨1509, 1517, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_531 :
    b6r4c_04_evBoxOk 4 ⟨1517, 1525, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_532 :
    b6r4c_04_evBoxOk 4 ⟨1525, 1533, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_533 :
    b6r4c_04_evBoxOk 4 ⟨1533, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_534 :
    b6r4c_04_evBoxOk 4 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_535 :
    b6r4c_04_evBoxOk 4 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_536 :
    b6r4c_04_evBoxOk 4 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_537 :
    b6r4c_04_evBoxOk 4 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_538 :
    b6r4c_04_evBoxOk 4 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_539 :
    b6r4c_04_evBoxOk 4 ⟨1581, 1589, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_540 :
    b6r4c_04_evBoxOk 4 ⟨1589, 1597, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_541 :
    b6r4c_04_evBoxOk 4 ⟨1597, 1605, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_542 :
    b6r4c_04_evBoxOk 4 ⟨1605, 1621, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_543 :
    b6r4c_04_evBoxOk 4 ⟨1621, 1637, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_544 :
    b6r4c_04_evBoxOk 4 ⟨1637, 1653, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_545 :
    b6r4c_04_evBoxOk 4 ⟨1653, 1669, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_546 :
    b6r4c_04_evBoxOk 4 ⟨1669, 1685, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_547 :
    b6r4c_04_evBoxOk 4 ⟨1685, 1701, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_548 :
    b6r4c_04_evBoxOk 4 ⟨1701, 1717, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_549 :
    b6r4c_04_evBoxOk 4 ⟨1717, 1733, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_550 :
    b6r4c_04_evBoxOk 4 ⟨1733, 1749, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_551 :
    b6r4c_04_evBoxOk 4 ⟨1749, 1765, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_552 :
    b6r4c_04_evBoxOk 4 ⟨1765, 1781, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_553 :
    b6r4c_04_evBoxOk 4 ⟨1781, 1797, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_554 :
    b6r4c_04_evBoxOk 4 ⟨1797, 1813, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_555 :
    b6r4c_04_evBoxOk 4 ⟨1813, 1829, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_556 :
    b6r4c_04_evBoxOk 4 ⟨1829, 1845, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_557 :
    b6r4c_04_evBoxOk 4 ⟨1845, 1861, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_558 :
    b6r4c_04_evBoxOk 4 ⟨1861, 1877, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_559 :
    b6r4c_04_evBoxOk 4 ⟨1877, 1909, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_560 :
    b6r4c_04_evBoxOk 4 ⟨1909, 1941, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_561 :
    b6r4c_04_evBoxOk 4 ⟨1941, 1973, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_562 :
    b6r4c_04_evBoxOk 4 ⟨1973, 2005, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_563 :
    b6r4c_04_evBoxOk 4 ⟨2005, 2037, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_564 :
    b6r4c_04_evBoxOk 4 ⟨2037, 2069, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_565 :
    b6r4c_04_evBoxOk 4 ⟨2069, 2101, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_566 :
    b6r4c_04_evBoxOk 4 ⟨2101, 2133, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_567 :
    b6r4c_04_evBoxOk 4 ⟨2133, 2165, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_568 :
    b6r4c_04_evBoxOk 4 ⟨2165, 2197, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_569 :
    b6r4c_04_evBoxOk 4 ⟨2197, 2229, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_570 :
    b6r4c_04_evBoxOk 4 ⟨2229, 2261, 128, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_571 :
    b6r4c_04_evBoxOk 4 ⟨2261, 2293, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_572 :
    b6r4c_04_evBoxOk 4 ⟨2293, 2325, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_573 :
    b6r4c_04_evBoxOk 4 ⟨2325, 2357, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_574 :
    b6r4c_04_evBoxOk 4 ⟨2357, 2389, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_575 :
    b6r4c_04_evBoxOk 4 ⟨2389, 2421, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_576 :
    b6r4c_04_evBoxOk 4 ⟨2421, 2453, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_577 :
    b6r4c_04_evBoxOk 4 ⟨2453, 2517, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_578 :
    b6r4c_04_evBoxOk 4 ⟨2517, 2581, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_579 :
    b6r4c_04_evBoxOk 4 ⟨2581, 2645, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_580 :
    b6r4c_04_evBoxOk 4 ⟨2645, 2709, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_581 :
    b6r4c_04_evBoxOk 4 ⟨2709, 2773, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_582 :
    b6r4c_04_evBoxOk 4 ⟨2773, 2837, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_583 :
    b6r4c_04_evBoxOk 4 ⟨2837, 2901, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_584 :
    b6r4c_04_evBoxOk 4 ⟨2901, 2965, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_585 :
    b6r4c_04_evBoxOk 4 ⟨2965, 3029, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_586 :
    b6r4c_04_evBoxOk 4 ⟨3029, 3093, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_587 :
    b6r4c_04_evBoxOk 4 ⟨3093, 3157, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_588 :
    b6r4c_04_evBoxOk 4 ⟨3157, 3221, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_589 :
    b6r4c_04_evBoxOk 4 ⟨3221, 3285, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_590 :
    b6r4c_04_evBoxOk 4 ⟨3285, 3349, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_591 :
    b6r4c_04_evBoxOk 4 ⟨3349, 3413, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_592 :
    b6r4c_04_evBoxOk 4 ⟨3413, 3477, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_593 :
    b6r4c_04_evBoxOk 4 ⟨3477, 3541, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_594 :
    b6r4c_04_evBoxOk 4 ⟨3541, 3605, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_595 :
    b6r4c_04_evBoxOk 4 ⟨3605, 3669, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_596 :
    b6r4c_04_evBoxOk 4 ⟨3669, 3797, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_597 :
    b6r4c_04_evBoxOk 4 ⟨3797, 3925, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_598 :
    b6r4c_04_evBoxOk 4 ⟨3925, 4053, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_599 :
    b6r4c_04_evBoxOk 4 ⟨4053, 4181, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_600 :
    b6r4c_04_evBoxOk 4 ⟨4181, 4309, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_601 :
    b6r4c_04_evBoxOk 4 ⟨4309, 4437, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_602 :
    b6r4c_04_evBoxOk 4 ⟨4437, 4565, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_603 :
    b6r4c_04_evBoxOk 4 ⟨4565, 4693, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_604 :
    b6r4c_04_evBoxOk 4 ⟨4693, 4821, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_605 :
    b6r4c_04_evBoxOk 4 ⟨4821, 4949, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_606 :
    b6r4c_04_evBoxOk 4 ⟨4949, 5077, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_607 :
    b6r4c_04_evBoxOk 4 ⟨5077, 5205, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_608 :
    b6r4c_04_evBoxOk 4 ⟨5205, 5333, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_609 :
    b6r4c_04_evBoxOk 4 ⟨5333, 5461, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_610 :
    b6r4c_04_evBoxOk 4 ⟨5461, 5589, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_611 :
    b6r4c_04_evBoxOk 4 ⟨5589, 5717, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_612 :
    b6r4c_04_evBoxOk 4 ⟨5717, 5845, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_613 :
    b6r4c_04_evBoxOk 4 ⟨5845, 5973, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_614 :
    b6r4c_04_evBoxOk 4 ⟨5973, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_04_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1396 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      5 1 (b6r4c_04_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_59 <|
  hr
private theorem b6r4c_04_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      811 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1396 256 (b6r4c_04_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_119 <|
  hr
private theorem b6r4c_04_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1877 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      811 128 (b6r4c_04_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_179 <|
  hr
private theorem b6r4c_04_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      988 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1877 256 (b6r4c_04_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_239 <|
  hr
private theorem b6r4c_04_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1048 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      988 128 (b6r4c_04_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_299 <|
  hr
private theorem b6r4c_04_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1133 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1048 128 (b6r4c_04_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_359 <|
  hr
private theorem b6r4c_04_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1253 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1133 128 (b6r4c_04_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_419 <|
  hr
private theorem b6r4c_04_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1330 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1253 128 (b6r4c_04_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_479 <|
  hr
private theorem b6r4c_04_ev4_ok_s8 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1589 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1330 128 (b6r4c_04_ev4_boxes_c8 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_536 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_537 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_538 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_539 <|
  hr
private theorem b6r4c_04_ev4_ok_s9 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      4181 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      1589 128 (b6r4c_04_ev4_boxes_c9 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_540 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_541 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_542 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_543 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_544 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_545 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_546 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_547 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_548 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_549 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_550 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_551 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_552 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_553 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_554 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_555 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_556 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_557 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_558 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_559 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_560 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_561 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_562 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_563 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_564 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_565 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_566 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_567 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_568 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_569 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_570 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_571 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_572 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_573 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_574 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_575 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_576 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_577 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_578 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_579 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_580 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_581 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_582 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_583 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_584 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_585 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_586 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_587 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_588 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_589 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_590 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_591 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_592 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_593 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_594 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_595 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_596 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_597 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_598 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_599 <|
  hr
private theorem b6r4c_04_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      4181 128 b6r4c_04_ev4_boxes_c10 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_600 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_601 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_602 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_603 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_604 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_605 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_606 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_607 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_608 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_609 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_610 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_611 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_612 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_613 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_ev4_614 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r4c_04_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_m11 b6r4c_04_m12 b6r4c_04_m22
      b6r4c_04_m11Col b6r4c_04_m12Col b6r4c_04_m22Col
      b6r4c_04_hsI b6r4c_04_hσI b6r4c_04_heI
      4 48 1
      5 1 b6r4c_04_ev4_boxes = true :=
  b6r4c_04_ev4_ok_s0 <|
  b6r4c_04_ev4_ok_s1 <|
  b6r4c_04_ev4_ok_s2 <|
  b6r4c_04_ev4_ok_s3 <|
  b6r4c_04_ev4_ok_s4 <|
  b6r4c_04_ev4_ok_s5 <|
  b6r4c_04_ev4_ok_s6 <|
  b6r4c_04_ev4_ok_s7 <|
  b6r4c_04_ev4_ok_s8 <|
  b6r4c_04_ev4_ok_s9 <|
  b6r4c_04_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
