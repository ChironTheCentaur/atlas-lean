/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH05Core

/-!
# Mixed Even Chunk 2 for `[0.51735,0.5177]x[1.39725,1.3975]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6sh_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_05_ev4_0 :
    b6sh_05_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_1 :
    b6sh_05_evBoxOk 4 ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_2 :
    b6sh_05_evBoxOk 4 ⟨1282, 1283, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_3 :
    b6sh_05_evBoxOk 4 ⟨1283, 1285, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_4 :
    b6sh_05_evBoxOk 4 ⟨1285, 1287, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_5 :
    b6sh_05_evBoxOk 4 ⟨1287, 1289, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_6 :
    b6sh_05_evBoxOk 4 ⟨1289, 1291, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_7 :
    b6sh_05_evBoxOk 4 ⟨1291, 1293, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_8 :
    b6sh_05_evBoxOk 4 ⟨1293, 1294, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_9 :
    b6sh_05_evBoxOk 4 ⟨1294, 1295, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_10 :
    b6sh_05_evBoxOk 4 ⟨1295, 1296, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_11 :
    b6sh_05_evBoxOk 4 ⟨1296, 1297, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_12 :
    b6sh_05_evBoxOk 4 ⟨1297, 1298, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_13 :
    b6sh_05_evBoxOk 4 ⟨1298, 1299, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_14 :
    b6sh_05_evBoxOk 4 ⟨1299, 1300, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_15 :
    b6sh_05_evBoxOk 4 ⟨1300, 1301, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_16 :
    b6sh_05_evBoxOk 4 ⟨1301, 1302, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_17 :
    b6sh_05_evBoxOk 4 ⟨1302, 1303, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_18 :
    b6sh_05_evBoxOk 4 ⟨1303, 1304, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_19 :
    b6sh_05_evBoxOk 4 ⟨1304, 1305, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_20 :
    b6sh_05_evBoxOk 4 ⟨1305, 1306, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_21 :
    b6sh_05_evBoxOk 4 ⟨1306, 1307, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_22 :
    b6sh_05_evBoxOk 4 ⟨1307, 1308, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_23 :
    b6sh_05_evBoxOk 4 ⟨654, 655, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_24 :
    b6sh_05_evBoxOk 4 ⟨655, 656, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_25 :
    b6sh_05_evBoxOk 4 ⟨656, 657, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_26 :
    b6sh_05_evBoxOk 4 ⟨657, 658, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_27 :
    b6sh_05_evBoxOk 4 ⟨658, 659, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_28 :
    b6sh_05_evBoxOk 4 ⟨659, 660, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_29 :
    b6sh_05_evBoxOk 4 ⟨660, 661, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_30 :
    b6sh_05_evBoxOk 4 ⟨661, 662, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_31 :
    b6sh_05_evBoxOk 4 ⟨662, 663, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_32 :
    b6sh_05_evBoxOk 4 ⟨663, 664, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_33 :
    b6sh_05_evBoxOk 4 ⟨664, 665, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_34 :
    b6sh_05_evBoxOk 4 ⟨665, 666, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_35 :
    b6sh_05_evBoxOk 4 ⟨666, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_36 :
    b6sh_05_evBoxOk 4 ⟨667, 668, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_37 :
    b6sh_05_evBoxOk 4 ⟨668, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_38 :
    b6sh_05_evBoxOk 4 ⟨669, 670, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_39 :
    b6sh_05_evBoxOk 4 ⟨670, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_40 :
    b6sh_05_evBoxOk 4 ⟨671, 672, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_41 :
    b6sh_05_evBoxOk 4 ⟨672, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_42 :
    b6sh_05_evBoxOk 4 ⟨673, 674, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_43 :
    b6sh_05_evBoxOk 4 ⟨674, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_44 :
    b6sh_05_evBoxOk 4 ⟨675, 676, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_45 :
    b6sh_05_evBoxOk 4 ⟨676, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_46 :
    b6sh_05_evBoxOk 4 ⟨677, 678, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_47 :
    b6sh_05_evBoxOk 4 ⟨678, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_48 :
    b6sh_05_evBoxOk 4 ⟨679, 680, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_49 :
    b6sh_05_evBoxOk 4 ⟨680, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_50 :
    b6sh_05_evBoxOk 4 ⟨681, 682, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_51 :
    b6sh_05_evBoxOk 4 ⟨1364, 1365, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_52 :
    b6sh_05_evBoxOk 4 ⟨1365, 1366, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_53 :
    b6sh_05_evBoxOk 4 ⟨1366, 1367, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_54 :
    b6sh_05_evBoxOk 4 ⟨1367, 1368, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_55 :
    b6sh_05_evBoxOk 4 ⟨1368, 1369, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_56 :
    b6sh_05_evBoxOk 4 ⟨1369, 1370, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_57 :
    b6sh_05_evBoxOk 4 ⟨1370, 1371, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_58 :
    b6sh_05_evBoxOk 4 ⟨1371, 1372, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_59 :
    b6sh_05_evBoxOk 4 ⟨1372, 1373, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_60 :
    b6sh_05_evBoxOk 4 ⟨1373, 1374, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_61 :
    b6sh_05_evBoxOk 4 ⟨1374, 1375, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_62 :
    b6sh_05_evBoxOk 4 ⟨1375, 1376, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_63 :
    b6sh_05_evBoxOk 4 ⟨1376, 1377, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_64 :
    b6sh_05_evBoxOk 4 ⟨1377, 1378, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_65 :
    b6sh_05_evBoxOk 4 ⟨1378, 1379, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_66 :
    b6sh_05_evBoxOk 4 ⟨1379, 1380, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_67 :
    b6sh_05_evBoxOk 4 ⟨1380, 1381, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_68 :
    b6sh_05_evBoxOk 4 ⟨1381, 1382, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_69 :
    b6sh_05_evBoxOk 4 ⟨1382, 1383, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_70 :
    b6sh_05_evBoxOk 4 ⟨1383, 1384, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_71 :
    b6sh_05_evBoxOk 4 ⟨1384, 1385, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_72 :
    b6sh_05_evBoxOk 4 ⟨1385, 1386, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_73 :
    b6sh_05_evBoxOk 4 ⟨1386, 1387, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_74 :
    b6sh_05_evBoxOk 4 ⟨1387, 1388, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_75 :
    b6sh_05_evBoxOk 4 ⟨1388, 1389, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_76 :
    b6sh_05_evBoxOk 4 ⟨1389, 1391, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_77 :
    b6sh_05_evBoxOk 4 ⟨1391, 1393, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_78 :
    b6sh_05_evBoxOk 4 ⟨1393, 1395, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_79 :
    b6sh_05_evBoxOk 4 ⟨1395, 1397, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_80 :
    b6sh_05_evBoxOk 4 ⟨1397, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_81 :
    b6sh_05_evBoxOk 4 ⟨1399, 1401, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_82 :
    b6sh_05_evBoxOk 4 ⟨1401, 1403, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_83 :
    b6sh_05_evBoxOk 4 ⟨1403, 1405, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_84 :
    b6sh_05_evBoxOk 4 ⟨1405, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_85 :
    b6sh_05_evBoxOk 4 ⟨1407, 1409, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_86 :
    b6sh_05_evBoxOk 4 ⟨1409, 1411, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_87 :
    b6sh_05_evBoxOk 4 ⟨1411, 1413, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_88 :
    b6sh_05_evBoxOk 4 ⟨1413, 1415, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_89 :
    b6sh_05_evBoxOk 4 ⟨1415, 1417, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_90 :
    b6sh_05_evBoxOk 4 ⟨1417, 1419, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_91 :
    b6sh_05_evBoxOk 4 ⟨1419, 1421, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_92 :
    b6sh_05_evBoxOk 4 ⟨1421, 1423, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_93 :
    b6sh_05_evBoxOk 4 ⟨1423, 1427, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_94 :
    b6sh_05_evBoxOk 4 ⟨1427, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_95 :
    b6sh_05_evBoxOk 4 ⟨1431, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_96 :
    b6sh_05_evBoxOk 4 ⟨1435, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_97 :
    b6sh_05_evBoxOk 4 ⟨1439, 1443, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_98 :
    b6sh_05_evBoxOk 4 ⟨1443, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_99 :
    b6sh_05_evBoxOk 4 ⟨1447, 1451, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_100 :
    b6sh_05_evBoxOk 4 ⟨1451, 1455, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_101 :
    b6sh_05_evBoxOk 4 ⟨1455, 1459, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_102 :
    b6sh_05_evBoxOk 4 ⟨1459, 1463, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_103 :
    b6sh_05_evBoxOk 4 ⟨1463, 1467, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_104 :
    b6sh_05_evBoxOk 4 ⟨1467, 1471, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_105 :
    b6sh_05_evBoxOk 4 ⟨1471, 1475, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_106 :
    b6sh_05_evBoxOk 4 ⟨1475, 1479, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_107 :
    b6sh_05_evBoxOk 4 ⟨1479, 1483, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_108 :
    b6sh_05_evBoxOk 4 ⟨1483, 1487, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_109 :
    b6sh_05_evBoxOk 4 ⟨1487, 1491, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_110 :
    b6sh_05_evBoxOk 4 ⟨1491, 1495, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_111 :
    b6sh_05_evBoxOk 4 ⟨1495, 1499, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_112 :
    b6sh_05_evBoxOk 4 ⟨1499, 1503, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_113 :
    b6sh_05_evBoxOk 4 ⟨1503, 1507, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_114 :
    b6sh_05_evBoxOk 4 ⟨1507, 1511, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_115 :
    b6sh_05_evBoxOk 4 ⟨1511, 1515, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_116 :
    b6sh_05_evBoxOk 4 ⟨1515, 1519, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_117 :
    b6sh_05_evBoxOk 4 ⟨1519, 1523, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_118 :
    b6sh_05_evBoxOk 4 ⟨1523, 1527, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_119 :
    b6sh_05_evBoxOk 4 ⟨1527, 1531, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_120 :
    b6sh_05_evBoxOk 4 ⟨1531, 1535, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_121 :
    b6sh_05_evBoxOk 4 ⟨1535, 1539, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_122 :
    b6sh_05_evBoxOk 4 ⟨1539, 1547, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_123 :
    b6sh_05_evBoxOk 4 ⟨1547, 1555, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_124 :
    b6sh_05_evBoxOk 4 ⟨1555, 1563, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_125 :
    b6sh_05_evBoxOk 4 ⟨1563, 1571, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_126 :
    b6sh_05_evBoxOk 4 ⟨1571, 1579, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_127 :
    b6sh_05_evBoxOk 4 ⟨1579, 1587, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_128 :
    b6sh_05_evBoxOk 4 ⟨1587, 1595, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_129 :
    b6sh_05_evBoxOk 4 ⟨1595, 1603, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_130 :
    b6sh_05_evBoxOk 4 ⟨1603, 1611, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_131 :
    b6sh_05_evBoxOk 4 ⟨1611, 1619, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_132 :
    b6sh_05_evBoxOk 4 ⟨1619, 1627, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_133 :
    b6sh_05_evBoxOk 4 ⟨1627, 1635, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_134 :
    b6sh_05_evBoxOk 4 ⟨1635, 1643, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_135 :
    b6sh_05_evBoxOk 4 ⟨1643, 1651, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_136 :
    b6sh_05_evBoxOk 4 ⟨1651, 1659, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_137 :
    b6sh_05_evBoxOk 4 ⟨1659, 1667, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_138 :
    b6sh_05_evBoxOk 4 ⟨1667, 1675, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_139 :
    b6sh_05_evBoxOk 4 ⟨1675, 1683, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_140 :
    b6sh_05_evBoxOk 4 ⟨1683, 1691, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_141 :
    b6sh_05_evBoxOk 4 ⟨1691, 1699, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_142 :
    b6sh_05_evBoxOk 4 ⟨1699, 1707, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_143 :
    b6sh_05_evBoxOk 4 ⟨1707, 1715, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_144 :
    b6sh_05_evBoxOk 4 ⟨1715, 1719, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_145 :
    b6sh_05_evBoxOk 4 ⟨1719, 1723, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_146 :
    b6sh_05_evBoxOk 4 ⟨1723, 1727, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_147 :
    b6sh_05_evBoxOk 4 ⟨1727, 1731, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_148 :
    b6sh_05_evBoxOk 4 ⟨1731, 1735, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_149 :
    b6sh_05_evBoxOk 4 ⟨1735, 1739, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_150 :
    b6sh_05_evBoxOk 4 ⟨1739, 1743, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_151 :
    b6sh_05_evBoxOk 4 ⟨1743, 1747, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_152 :
    b6sh_05_evBoxOk 4 ⟨1747, 1751, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_153 :
    b6sh_05_evBoxOk 4 ⟨1751, 1755, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_154 :
    b6sh_05_evBoxOk 4 ⟨1755, 1759, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_155 :
    b6sh_05_evBoxOk 4 ⟨1759, 1763, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_156 :
    b6sh_05_evBoxOk 4 ⟨1763, 1767, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_157 :
    b6sh_05_evBoxOk 4 ⟨1767, 1771, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_158 :
    b6sh_05_evBoxOk 4 ⟨1771, 1775, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_159 :
    b6sh_05_evBoxOk 4 ⟨1775, 1779, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_160 :
    b6sh_05_evBoxOk 4 ⟨1779, 1783, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_161 :
    b6sh_05_evBoxOk 4 ⟨1783, 1787, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_162 :
    b6sh_05_evBoxOk 4 ⟨1787, 1791, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_163 :
    b6sh_05_evBoxOk 4 ⟨1791, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_164 :
    b6sh_05_evBoxOk 4 ⟨1795, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_165 :
    b6sh_05_evBoxOk 4 ⟨1799, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_166 :
    b6sh_05_evBoxOk 4 ⟨1803, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_167 :
    b6sh_05_evBoxOk 4 ⟨1807, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_168 :
    b6sh_05_evBoxOk 4 ⟨1811, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_169 :
    b6sh_05_evBoxOk 4 ⟨1815, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_170 :
    b6sh_05_evBoxOk 4 ⟨1819, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_171 :
    b6sh_05_evBoxOk 4 ⟨1823, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_172 :
    b6sh_05_evBoxOk 4 ⟨1827, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_173 :
    b6sh_05_evBoxOk 4 ⟨1831, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_174 :
    b6sh_05_evBoxOk 4 ⟨1835, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_175 :
    b6sh_05_evBoxOk 4 ⟨1837, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_176 :
    b6sh_05_evBoxOk 4 ⟨1839, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_177 :
    b6sh_05_evBoxOk 4 ⟨1841, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_178 :
    b6sh_05_evBoxOk 4 ⟨1843, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_179 :
    b6sh_05_evBoxOk 4 ⟨1845, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_180 :
    b6sh_05_evBoxOk 4 ⟨1847, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_181 :
    b6sh_05_evBoxOk 4 ⟨1849, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_182 :
    b6sh_05_evBoxOk 4 ⟨1851, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_183 :
    b6sh_05_evBoxOk 4 ⟨1853, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_184 :
    b6sh_05_evBoxOk 4 ⟨1855, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_185 :
    b6sh_05_evBoxOk 4 ⟨1857, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_186 :
    b6sh_05_evBoxOk 4 ⟨1859, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_187 :
    b6sh_05_evBoxOk 4 ⟨1861, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_188 :
    b6sh_05_evBoxOk 4 ⟨1863, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_189 :
    b6sh_05_evBoxOk 4 ⟨1865, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_190 :
    b6sh_05_evBoxOk 4 ⟨1867, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_191 :
    b6sh_05_evBoxOk 4 ⟨1869, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_192 :
    b6sh_05_evBoxOk 4 ⟨1871, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_193 :
    b6sh_05_evBoxOk 4 ⟨1873, 1875, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_194 :
    b6sh_05_evBoxOk 4 ⟨1875, 1877, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_195 :
    b6sh_05_evBoxOk 4 ⟨1877, 1879, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_196 :
    b6sh_05_evBoxOk 4 ⟨1879, 1881, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_197 :
    b6sh_05_evBoxOk 4 ⟨1881, 1883, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_198 :
    b6sh_05_evBoxOk 4 ⟨1883, 1885, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_199 :
    b6sh_05_evBoxOk 4 ⟨1885, 1886, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_200 :
    b6sh_05_evBoxOk 4 ⟨1886, 1887, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_201 :
    b6sh_05_evBoxOk 4 ⟨1887, 1888, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_202 :
    b6sh_05_evBoxOk 4 ⟨1888, 1889, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_203 :
    b6sh_05_evBoxOk 4 ⟨1889, 1890, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_204 :
    b6sh_05_evBoxOk 4 ⟨1890, 1891, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_205 :
    b6sh_05_evBoxOk 4 ⟨1891, 1892, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_206 :
    b6sh_05_evBoxOk 4 ⟨1892, 1893, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_207 :
    b6sh_05_evBoxOk 4 ⟨1893, 1894, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_208 :
    b6sh_05_evBoxOk 4 ⟨1894, 1895, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_209 :
    b6sh_05_evBoxOk 4 ⟨1895, 1896, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_210 :
    b6sh_05_evBoxOk 4 ⟨1896, 1897, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_211 :
    b6sh_05_evBoxOk 4 ⟨1897, 1898, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_212 :
    b6sh_05_evBoxOk 4 ⟨1898, 1899, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_213 :
    b6sh_05_evBoxOk 4 ⟨1899, 1900, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_214 :
    b6sh_05_evBoxOk 4 ⟨1900, 1901, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_215 :
    b6sh_05_evBoxOk 4 ⟨1901, 1902, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_216 :
    b6sh_05_evBoxOk 4 ⟨1902, 1903, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_217 :
    b6sh_05_evBoxOk 4 ⟨1903, 1904, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_218 :
    b6sh_05_evBoxOk 4 ⟨1904, 1905, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_219 :
    b6sh_05_evBoxOk 4 ⟨1905, 1906, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_220 :
    b6sh_05_evBoxOk 4 ⟨1906, 1907, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_221 :
    b6sh_05_evBoxOk 4 ⟨1907, 1908, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_222 :
    b6sh_05_evBoxOk 4 ⟨1908, 1909, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_223 :
    b6sh_05_evBoxOk 4 ⟨1909, 1910, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_224 :
    b6sh_05_evBoxOk 4 ⟨1910, 1911, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_225 :
    b6sh_05_evBoxOk 4 ⟨1911, 1912, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_226 :
    b6sh_05_evBoxOk 4 ⟨1912, 1913, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_227 :
    b6sh_05_evBoxOk 4 ⟨1913, 1914, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_228 :
    b6sh_05_evBoxOk 4 ⟨1914, 1915, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_229 :
    b6sh_05_evBoxOk 4 ⟨1915, 1916, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_230 :
    b6sh_05_evBoxOk 4 ⟨1916, 1917, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_231 :
    b6sh_05_evBoxOk 4 ⟨1917, 1918, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_232 :
    b6sh_05_evBoxOk 4 ⟨1918, 1919, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_233 :
    b6sh_05_evBoxOk 4 ⟨1919, 1920, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_234 :
    b6sh_05_evBoxOk 4 ⟨1920, 1921, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_235 :
    b6sh_05_evBoxOk 4 ⟨1921, 1922, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_236 :
    b6sh_05_evBoxOk 4 ⟨1922, 1923, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_237 :
    b6sh_05_evBoxOk 4 ⟨1923, 1924, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_238 :
    b6sh_05_evBoxOk 4 ⟨1924, 1925, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_239 :
    b6sh_05_evBoxOk 4 ⟨1925, 1926, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_240 :
    b6sh_05_evBoxOk 4 ⟨963, 964, 128, 21, 9, 2⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_241 :
    b6sh_05_evBoxOk 4 ⟨964, 965, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_242 :
    b6sh_05_evBoxOk 4 ⟨965, 966, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_243 :
    b6sh_05_evBoxOk 4 ⟨966, 967, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_244 :
    b6sh_05_evBoxOk 4 ⟨967, 968, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_245 :
    b6sh_05_evBoxOk 4 ⟨968, 969, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_246 :
    b6sh_05_evBoxOk 4 ⟨969, 970, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_247 :
    b6sh_05_evBoxOk 4 ⟨970, 971, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_248 :
    b6sh_05_evBoxOk 4 ⟨971, 972, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_249 :
    b6sh_05_evBoxOk 4 ⟨972, 973, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_250 :
    b6sh_05_evBoxOk 4 ⟨973, 974, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_251 :
    b6sh_05_evBoxOk 4 ⟨974, 975, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_252 :
    b6sh_05_evBoxOk 4 ⟨975, 976, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_253 :
    b6sh_05_evBoxOk 4 ⟨976, 977, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_254 :
    b6sh_05_evBoxOk 4 ⟨977, 978, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_255 :
    b6sh_05_evBoxOk 4 ⟨978, 979, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_256 :
    b6sh_05_evBoxOk 4 ⟨979, 980, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_257 :
    b6sh_05_evBoxOk 4 ⟨980, 981, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_258 :
    b6sh_05_evBoxOk 4 ⟨981, 982, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_259 :
    b6sh_05_evBoxOk 4 ⟨982, 983, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_260 :
    b6sh_05_evBoxOk 4 ⟨983, 984, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_261 :
    b6sh_05_evBoxOk 4 ⟨984, 985, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_262 :
    b6sh_05_evBoxOk 4 ⟨985, 986, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_263 :
    b6sh_05_evBoxOk 4 ⟨986, 987, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_264 :
    b6sh_05_evBoxOk 4 ⟨987, 988, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_265 :
    b6sh_05_evBoxOk 4 ⟨988, 989, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_266 :
    b6sh_05_evBoxOk 4 ⟨989, 990, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_267 :
    b6sh_05_evBoxOk 4 ⟨990, 991, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_268 :
    b6sh_05_evBoxOk 4 ⟨991, 992, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_269 :
    b6sh_05_evBoxOk 4 ⟨992, 993, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_270 :
    b6sh_05_evBoxOk 4 ⟨993, 994, 128, 21, 9, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_271 :
    b6sh_05_evBoxOk 4 ⟨994, 995, 128, 21, 9, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_272 :
    b6sh_05_evBoxOk 4 ⟨995, 996, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_273 :
    b6sh_05_evBoxOk 4 ⟨996, 997, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_274 :
    b6sh_05_evBoxOk 4 ⟨997, 998, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_275 :
    b6sh_05_evBoxOk 4 ⟨998, 999, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_276 :
    b6sh_05_evBoxOk 4 ⟨999, 1000, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_277 :
    b6sh_05_evBoxOk 4 ⟨1000, 1001, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_278 :
    b6sh_05_evBoxOk 4 ⟨1001, 1002, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_279 :
    b6sh_05_evBoxOk 4 ⟨1002, 1003, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_280 :
    b6sh_05_evBoxOk 4 ⟨1003, 1004, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_281 :
    b6sh_05_evBoxOk 4 ⟨1004, 1005, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_282 :
    b6sh_05_evBoxOk 4 ⟨1005, 1006, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_283 :
    b6sh_05_evBoxOk 4 ⟨1006, 1007, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_284 :
    b6sh_05_evBoxOk 4 ⟨1007, 1008, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_285 :
    b6sh_05_evBoxOk 4 ⟨1008, 1009, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_286 :
    b6sh_05_evBoxOk 4 ⟨1009, 1010, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_287 :
    b6sh_05_evBoxOk 4 ⟨1010, 1011, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_288 :
    b6sh_05_evBoxOk 4 ⟨1011, 1012, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_289 :
    b6sh_05_evBoxOk 4 ⟨1012, 1013, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_290 :
    b6sh_05_evBoxOk 4 ⟨1013, 1014, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_291 :
    b6sh_05_evBoxOk 4 ⟨1014, 1015, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_292 :
    b6sh_05_evBoxOk 4 ⟨1015, 1016, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_293 :
    b6sh_05_evBoxOk 4 ⟨1016, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_294 :
    b6sh_05_evBoxOk 4 ⟨1017, 1018, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_295 :
    b6sh_05_evBoxOk 4 ⟨1018, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_296 :
    b6sh_05_evBoxOk 4 ⟨1019, 1020, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_297 :
    b6sh_05_evBoxOk 4 ⟨1020, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_298 :
    b6sh_05_evBoxOk 4 ⟨1021, 1022, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_299 :
    b6sh_05_evBoxOk 4 ⟨1022, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_300 :
    b6sh_05_evBoxOk 4 ⟨1023, 1024, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_301 :
    b6sh_05_evBoxOk 4 ⟨1024, 1025, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_302 :
    b6sh_05_evBoxOk 4 ⟨1025, 1026, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_303 :
    b6sh_05_evBoxOk 4 ⟨1026, 1027, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_304 :
    b6sh_05_evBoxOk 4 ⟨1027, 1028, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_305 :
    b6sh_05_evBoxOk 4 ⟨1028, 1029, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_306 :
    b6sh_05_evBoxOk 4 ⟨1029, 1030, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_307 :
    b6sh_05_evBoxOk 4 ⟨1030, 1031, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_308 :
    b6sh_05_evBoxOk 4 ⟨1031, 1033, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_309 :
    b6sh_05_evBoxOk 4 ⟨1033, 1035, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_310 :
    b6sh_05_evBoxOk 4 ⟨1035, 1037, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_311 :
    b6sh_05_evBoxOk 4 ⟨1037, 1039, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_312 :
    b6sh_05_evBoxOk 4 ⟨1039, 1041, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_313 :
    b6sh_05_evBoxOk 4 ⟨1041, 1043, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_314 :
    b6sh_05_evBoxOk 4 ⟨1043, 1045, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_315 :
    b6sh_05_evBoxOk 4 ⟨1045, 1047, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_316 :
    b6sh_05_evBoxOk 4 ⟨1047, 1049, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_317 :
    b6sh_05_evBoxOk 4 ⟨1049, 1051, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_318 :
    b6sh_05_evBoxOk 4 ⟨1051, 1053, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_319 :
    b6sh_05_evBoxOk 4 ⟨1053, 1055, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_320 :
    b6sh_05_evBoxOk 4 ⟨1055, 1057, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_321 :
    b6sh_05_evBoxOk 4 ⟨1057, 1059, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_322 :
    b6sh_05_evBoxOk 4 ⟨1059, 1061, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_323 :
    b6sh_05_evBoxOk 4 ⟨1061, 1063, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_324 :
    b6sh_05_evBoxOk 4 ⟨1063, 1065, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_325 :
    b6sh_05_evBoxOk 4 ⟨1065, 1067, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_326 :
    b6sh_05_evBoxOk 4 ⟨1067, 1069, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_327 :
    b6sh_05_evBoxOk 4 ⟨1069, 1071, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_328 :
    b6sh_05_evBoxOk 4 ⟨1071, 1073, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_329 :
    b6sh_05_evBoxOk 4 ⟨1073, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_330 :
    b6sh_05_evBoxOk 4 ⟨1075, 1077, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_331 :
    b6sh_05_evBoxOk 4 ⟨1077, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_332 :
    b6sh_05_evBoxOk 4 ⟨1079, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_333 :
    b6sh_05_evBoxOk 4 ⟨1081, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_334 :
    b6sh_05_evBoxOk 4 ⟨1083, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_335 :
    b6sh_05_evBoxOk 4 ⟨1085, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_336 :
    b6sh_05_evBoxOk 4 ⟨1087, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_337 :
    b6sh_05_evBoxOk 4 ⟨1089, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_338 :
    b6sh_05_evBoxOk 4 ⟨1091, 1095, 128, 20, 9, 2⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_339 :
    b6sh_05_evBoxOk 4 ⟨1095, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_340 :
    b6sh_05_evBoxOk 4 ⟨1099, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_341 :
    b6sh_05_evBoxOk 4 ⟨1103, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_342 :
    b6sh_05_evBoxOk 4 ⟨1107, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_343 :
    b6sh_05_evBoxOk 4 ⟨1111, 1115, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_344 :
    b6sh_05_evBoxOk 4 ⟨1115, 1119, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_345 :
    b6sh_05_evBoxOk 4 ⟨1119, 1123, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_346 :
    b6sh_05_evBoxOk 4 ⟨1123, 1127, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_347 :
    b6sh_05_evBoxOk 4 ⟨1127, 1131, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_348 :
    b6sh_05_evBoxOk 4 ⟨1131, 1135, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_349 :
    b6sh_05_evBoxOk 4 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_350 :
    b6sh_05_evBoxOk 4 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_351 :
    b6sh_05_evBoxOk 4 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_352 :
    b6sh_05_evBoxOk 4 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_353 :
    b6sh_05_evBoxOk 4 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_354 :
    b6sh_05_evBoxOk 4 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_355 :
    b6sh_05_evBoxOk 4 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_356 :
    b6sh_05_evBoxOk 4 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_357 :
    b6sh_05_evBoxOk 4 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_358 :
    b6sh_05_evBoxOk 4 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_359 :
    b6sh_05_evBoxOk 4 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_360 :
    b6sh_05_evBoxOk 4 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_361 :
    b6sh_05_evBoxOk 4 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_362 :
    b6sh_05_evBoxOk 4 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_363 :
    b6sh_05_evBoxOk 4 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_364 :
    b6sh_05_evBoxOk 4 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_365 :
    b6sh_05_evBoxOk 4 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_366 :
    b6sh_05_evBoxOk 4 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_367 :
    b6sh_05_evBoxOk 4 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_368 :
    b6sh_05_evBoxOk 4 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_369 :
    b6sh_05_evBoxOk 4 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_370 :
    b6sh_05_evBoxOk 4 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_371 :
    b6sh_05_evBoxOk 4 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_372 :
    b6sh_05_evBoxOk 4 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_373 :
    b6sh_05_evBoxOk 4 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_374 :
    b6sh_05_evBoxOk 4 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_375 :
    b6sh_05_evBoxOk 4 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_376 :
    b6sh_05_evBoxOk 4 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_377 :
    b6sh_05_evBoxOk 4 ⟨1247, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_378 :
    b6sh_05_evBoxOk 4 ⟨1251, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_379 :
    b6sh_05_evBoxOk 4 ⟨1255, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_380 :
    b6sh_05_evBoxOk 4 ⟨1259, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_381 :
    b6sh_05_evBoxOk 4 ⟨1263, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_382 :
    b6sh_05_evBoxOk 4 ⟨1267, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_383 :
    b6sh_05_evBoxOk 4 ⟨1271, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_384 :
    b6sh_05_evBoxOk 4 ⟨1275, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_385 :
    b6sh_05_evBoxOk 4 ⟨1279, 1283, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_386 :
    b6sh_05_evBoxOk 4 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_387 :
    b6sh_05_evBoxOk 4 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_388 :
    b6sh_05_evBoxOk 4 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_389 :
    b6sh_05_evBoxOk 4 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_390 :
    b6sh_05_evBoxOk 4 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_391 :
    b6sh_05_evBoxOk 4 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_392 :
    b6sh_05_evBoxOk 4 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_393 :
    b6sh_05_evBoxOk 4 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_394 :
    b6sh_05_evBoxOk 4 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_395 :
    b6sh_05_evBoxOk 4 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_396 :
    b6sh_05_evBoxOk 4 ⟨1303, 1305, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_397 :
    b6sh_05_evBoxOk 4 ⟨1305, 1307, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_398 :
    b6sh_05_evBoxOk 4 ⟨1307, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_399 :
    b6sh_05_evBoxOk 4 ⟨1309, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_400 :
    b6sh_05_evBoxOk 4 ⟨1311, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_401 :
    b6sh_05_evBoxOk 4 ⟨1313, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_402 :
    b6sh_05_evBoxOk 4 ⟨1315, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_403 :
    b6sh_05_evBoxOk 4 ⟨1317, 1319, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_404 :
    b6sh_05_evBoxOk 4 ⟨1319, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_405 :
    b6sh_05_evBoxOk 4 ⟨1321, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_406 :
    b6sh_05_evBoxOk 4 ⟨1323, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_407 :
    b6sh_05_evBoxOk 4 ⟨1325, 1327, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_408 :
    b6sh_05_evBoxOk 4 ⟨1327, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_409 :
    b6sh_05_evBoxOk 4 ⟨1329, 1331, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_410 :
    b6sh_05_evBoxOk 4 ⟨1331, 1333, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_411 :
    b6sh_05_evBoxOk 4 ⟨1333, 1335, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_412 :
    b6sh_05_evBoxOk 4 ⟨1335, 1337, 128, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_413 :
    b6sh_05_evBoxOk 4 ⟨1337, 1338, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_414 :
    b6sh_05_evBoxOk 4 ⟨1338, 1339, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_415 :
    b6sh_05_evBoxOk 4 ⟨1339, 1340, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_416 :
    b6sh_05_evBoxOk 4 ⟨1340, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_417 :
    b6sh_05_evBoxOk 4 ⟨1341, 1342, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_418 :
    b6sh_05_evBoxOk 4 ⟨1342, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_419 :
    b6sh_05_evBoxOk 4 ⟨1343, 1344, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_420 :
    b6sh_05_evBoxOk 4 ⟨1344, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_421 :
    b6sh_05_evBoxOk 4 ⟨1345, 1347, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_422 :
    b6sh_05_evBoxOk 4 ⟨1347, 1349, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_423 :
    b6sh_05_evBoxOk 4 ⟨1349, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_424 :
    b6sh_05_evBoxOk 4 ⟨1351, 1353, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_425 :
    b6sh_05_evBoxOk 4 ⟨1353, 1355, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_426 :
    b6sh_05_evBoxOk 4 ⟨1355, 1357, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_427 :
    b6sh_05_evBoxOk 4 ⟨1357, 1359, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_428 :
    b6sh_05_evBoxOk 4 ⟨1359, 1361, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_429 :
    b6sh_05_evBoxOk 4 ⟨1361, 1363, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_430 :
    b6sh_05_evBoxOk 4 ⟨1363, 1365, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_431 :
    b6sh_05_evBoxOk 4 ⟨1365, 1367, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_432 :
    b6sh_05_evBoxOk 4 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_433 :
    b6sh_05_evBoxOk 4 ⟨1369, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_434 :
    b6sh_05_evBoxOk 4 ⟨1371, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_435 :
    b6sh_05_evBoxOk 4 ⟨1373, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_436 :
    b6sh_05_evBoxOk 4 ⟨1375, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_437 :
    b6sh_05_evBoxOk 4 ⟨1377, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_438 :
    b6sh_05_evBoxOk 4 ⟨1379, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_439 :
    b6sh_05_evBoxOk 4 ⟨1381, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_440 :
    b6sh_05_evBoxOk 4 ⟨1383, 1387, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_441 :
    b6sh_05_evBoxOk 4 ⟨1387, 1391, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_442 :
    b6sh_05_evBoxOk 4 ⟨1391, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_443 :
    b6sh_05_evBoxOk 4 ⟨1395, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_444 :
    b6sh_05_evBoxOk 4 ⟨1399, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_445 :
    b6sh_05_evBoxOk 4 ⟨1403, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_446 :
    b6sh_05_evBoxOk 4 ⟨1407, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_447 :
    b6sh_05_evBoxOk 4 ⟨1411, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_448 :
    b6sh_05_evBoxOk 4 ⟨1415, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_449 :
    b6sh_05_evBoxOk 4 ⟨1419, 1423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_450 :
    b6sh_05_evBoxOk 4 ⟨1423, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_451 :
    b6sh_05_evBoxOk 4 ⟨1427, 1431, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_452 :
    b6sh_05_evBoxOk 4 ⟨1431, 1435, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_453 :
    b6sh_05_evBoxOk 4 ⟨1435, 1439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_454 :
    b6sh_05_evBoxOk 4 ⟨1439, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_455 :
    b6sh_05_evBoxOk 4 ⟨1443, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_456 :
    b6sh_05_evBoxOk 4 ⟨1447, 1451, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_457 :
    b6sh_05_evBoxOk 4 ⟨1451, 1459, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_458 :
    b6sh_05_evBoxOk 4 ⟨1459, 1467, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_459 :
    b6sh_05_evBoxOk 4 ⟨1467, 1475, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_460 :
    b6sh_05_evBoxOk 4 ⟨1475, 1483, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_461 :
    b6sh_05_evBoxOk 4 ⟨1483, 1491, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_462 :
    b6sh_05_evBoxOk 4 ⟨1491, 1499, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_463 :
    b6sh_05_evBoxOk 4 ⟨1499, 1507, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_464 :
    b6sh_05_evBoxOk 4 ⟨1507, 1515, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_465 :
    b6sh_05_evBoxOk 4 ⟨1515, 1523, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_466 :
    b6sh_05_evBoxOk 4 ⟨1523, 1531, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_467 :
    b6sh_05_evBoxOk 4 ⟨1531, 1539, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_468 :
    b6sh_05_evBoxOk 4 ⟨1539, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_469 :
    b6sh_05_evBoxOk 4 ⟨1547, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_470 :
    b6sh_05_evBoxOk 4 ⟨1555, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_471 :
    b6sh_05_evBoxOk 4 ⟨1563, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_472 :
    b6sh_05_evBoxOk 4 ⟨1571, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_473 :
    b6sh_05_evBoxOk 4 ⟨1579, 1587, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_474 :
    b6sh_05_evBoxOk 4 ⟨1587, 1603, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_475 :
    b6sh_05_evBoxOk 4 ⟨1603, 1619, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_476 :
    b6sh_05_evBoxOk 4 ⟨1619, 1635, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_477 :
    b6sh_05_evBoxOk 4 ⟨1635, 1651, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_478 :
    b6sh_05_evBoxOk 4 ⟨1651, 1667, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_479 :
    b6sh_05_evBoxOk 4 ⟨1667, 1683, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_480 :
    b6sh_05_evBoxOk 4 ⟨1683, 1699, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_481 :
    b6sh_05_evBoxOk 4 ⟨1699, 1715, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_482 :
    b6sh_05_evBoxOk 4 ⟨1715, 1731, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_483 :
    b6sh_05_evBoxOk 4 ⟨1731, 1747, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_484 :
    b6sh_05_evBoxOk 4 ⟨1747, 1763, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_485 :
    b6sh_05_evBoxOk 4 ⟨1763, 1779, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_486 :
    b6sh_05_evBoxOk 4 ⟨1779, 1795, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_487 :
    b6sh_05_evBoxOk 4 ⟨1795, 1811, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_488 :
    b6sh_05_evBoxOk 4 ⟨1811, 1827, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_489 :
    b6sh_05_evBoxOk 4 ⟨1827, 1843, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_490 :
    b6sh_05_evBoxOk 4 ⟨1843, 1859, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_491 :
    b6sh_05_evBoxOk 4 ⟨1859, 1891, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_492 :
    b6sh_05_evBoxOk 4 ⟨1891, 1923, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_493 :
    b6sh_05_evBoxOk 4 ⟨1923, 1955, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_494 :
    b6sh_05_evBoxOk 4 ⟨1955, 1987, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_495 :
    b6sh_05_evBoxOk 4 ⟨1987, 2019, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_496 :
    b6sh_05_evBoxOk 4 ⟨2019, 2051, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_497 :
    b6sh_05_evBoxOk 4 ⟨2051, 2083, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_498 :
    b6sh_05_evBoxOk 4 ⟨2083, 2115, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_499 :
    b6sh_05_evBoxOk 4 ⟨2115, 2147, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_500 :
    b6sh_05_evBoxOk 4 ⟨2147, 2179, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_501 :
    b6sh_05_evBoxOk 4 ⟨2179, 2211, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_502 :
    b6sh_05_evBoxOk 4 ⟨2211, 2243, 128, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_503 :
    b6sh_05_evBoxOk 4 ⟨2243, 2275, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_504 :
    b6sh_05_evBoxOk 4 ⟨2275, 2307, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_505 :
    b6sh_05_evBoxOk 4 ⟨2307, 2339, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_506 :
    b6sh_05_evBoxOk 4 ⟨2339, 2403, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_507 :
    b6sh_05_evBoxOk 4 ⟨2403, 2467, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_508 :
    b6sh_05_evBoxOk 4 ⟨2467, 2531, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_509 :
    b6sh_05_evBoxOk 4 ⟨2531, 2595, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_510 :
    b6sh_05_evBoxOk 4 ⟨2595, 2659, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_511 :
    b6sh_05_evBoxOk 4 ⟨2659, 2723, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_512 :
    b6sh_05_evBoxOk 4 ⟨2723, 2787, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_513 :
    b6sh_05_evBoxOk 4 ⟨2787, 2851, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_514 :
    b6sh_05_evBoxOk 4 ⟨2851, 2915, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_515 :
    b6sh_05_evBoxOk 4 ⟨2915, 2979, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_516 :
    b6sh_05_evBoxOk 4 ⟨2979, 3043, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_517 :
    b6sh_05_evBoxOk 4 ⟨3043, 3107, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_518 :
    b6sh_05_evBoxOk 4 ⟨3107, 3171, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_519 :
    b6sh_05_evBoxOk 4 ⟨3171, 3235, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_520 :
    b6sh_05_evBoxOk 4 ⟨3235, 3299, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_521 :
    b6sh_05_evBoxOk 4 ⟨3299, 3363, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_522 :
    b6sh_05_evBoxOk 4 ⟨3363, 3491, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_523 :
    b6sh_05_evBoxOk 4 ⟨3491, 3619, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_524 :
    b6sh_05_evBoxOk 4 ⟨3619, 3747, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_525 :
    b6sh_05_evBoxOk 4 ⟨3747, 3875, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_526 :
    b6sh_05_evBoxOk 4 ⟨3875, 4003, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_527 :
    b6sh_05_evBoxOk 4 ⟨4003, 4131, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_528 :
    b6sh_05_evBoxOk 4 ⟨4131, 4259, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_529 :
    b6sh_05_evBoxOk 4 ⟨4259, 4387, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_530 :
    b6sh_05_evBoxOk 4 ⟨4387, 4515, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_531 :
    b6sh_05_evBoxOk 4 ⟨4515, 4643, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_532 :
    b6sh_05_evBoxOk 4 ⟨4643, 4771, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_533 :
    b6sh_05_evBoxOk 4 ⟨4771, 4899, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_534 :
    b6sh_05_evBoxOk 4 ⟨4899, 5027, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_535 :
    b6sh_05_evBoxOk 4 ⟨5027, 5155, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_536 :
    b6sh_05_evBoxOk 4 ⟨5155, 5283, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_537 :
    b6sh_05_evBoxOk 4 ⟨5283, 5411, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_538 :
    b6sh_05_evBoxOk 4 ⟨5411, 5539, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_539 :
    b6sh_05_evBoxOk 4 ⟨5539, 5667, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_540 :
    b6sh_05_evBoxOk 4 ⟨5667, 5923, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_541 :
    b6sh_05_evBoxOk 4 ⟨5923, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_05_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1373 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      5 1 (b6sh_05_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_59 <|
  hr
private theorem b6sh_05_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1531 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1373 256 (b6sh_05_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_119 <|
  hr
private theorem b6sh_05_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1847 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1531 256 (b6sh_05_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_179 <|
  hr
private theorem b6sh_05_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1926 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1847 256 (b6sh_05_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_239 <|
  hr
private theorem b6sh_05_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1023 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1926 256 (b6sh_05_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_299 <|
  hr
private theorem b6sh_05_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1179 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1023 128 (b6sh_05_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_359 <|
  hr
private theorem b6sh_05_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1344 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1179 128 (b6sh_05_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_419 <|
  hr
private theorem b6sh_05_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1683 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1344 128 (b6sh_05_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_479 <|
  hr
private theorem b6sh_05_ev4_ok_s8 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      5667 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      1683 128 (b6sh_05_ev4_boxes_c8 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_536 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_537 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_538 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_539 <|
  hr
private theorem b6sh_05_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      5667 128 b6sh_05_ev4_boxes_c9 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_540 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_05_ev4_541 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6sh_05_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_m11 b6sh_05_m12 b6sh_05_m22
      b6sh_05_m11Col b6sh_05_m12Col b6sh_05_m22Col
      b6sh_05_hsI b6sh_05_hσI b6sh_05_heI
      4 48 1
      5 1 b6sh_05_ev4_boxes = true :=
  b6sh_05_ev4_ok_s0 <|
  b6sh_05_ev4_ok_s1 <|
  b6sh_05_ev4_ok_s2 <|
  b6sh_05_ev4_ok_s3 <|
  b6sh_05_ev4_ok_s4 <|
  b6sh_05_ev4_ok_s5 <|
  b6sh_05_ev4_ok_s6 <|
  b6sh_05_ev4_ok_s7 <|
  b6sh_05_ev4_ok_s8 <|
  b6sh_05_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
