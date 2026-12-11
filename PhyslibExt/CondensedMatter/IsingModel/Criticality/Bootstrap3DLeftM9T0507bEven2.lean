/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0507bCore

/-!
# Mixed Even Chunk 2 for `[0.5165,0.517]x[1.3935,1.394]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t05_07b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_07b_ev4_0 :
    m9t05_07b_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_1 :
    m9t05_07b_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_2 :
    m9t05_07b_evBoxOk 4 ⟨1283, 1285, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_3 :
    m9t05_07b_evBoxOk 4 ⟨1285, 1287, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_4 :
    m9t05_07b_evBoxOk 4 ⟨1287, 1289, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_5 :
    m9t05_07b_evBoxOk 4 ⟨1289, 1291, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_6 :
    m9t05_07b_evBoxOk 4 ⟨1291, 1293, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_7 :
    m9t05_07b_evBoxOk 4 ⟨1293, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_8 :
    m9t05_07b_evBoxOk 4 ⟨1295, 1297, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_9 :
    m9t05_07b_evBoxOk 4 ⟨1297, 1299, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_10 :
    m9t05_07b_evBoxOk 4 ⟨1299, 1301, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_11 :
    m9t05_07b_evBoxOk 4 ⟨1301, 1303, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_12 :
    m9t05_07b_evBoxOk 4 ⟨1303, 1305, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_13 :
    m9t05_07b_evBoxOk 4 ⟨1305, 1307, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_14 :
    m9t05_07b_evBoxOk 4 ⟨1307, 1309, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_15 :
    m9t05_07b_evBoxOk 4 ⟨1309, 1311, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_16 :
    m9t05_07b_evBoxOk 4 ⟨1311, 1313, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_17 :
    m9t05_07b_evBoxOk 4 ⟨1313, 1315, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_18 :
    m9t05_07b_evBoxOk 4 ⟨1315, 1317, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_19 :
    m9t05_07b_evBoxOk 4 ⟨1317, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_20 :
    m9t05_07b_evBoxOk 4 ⟨1319, 1321, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_21 :
    m9t05_07b_evBoxOk 4 ⟨1321, 1323, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_22 :
    m9t05_07b_evBoxOk 4 ⟨1323, 1325, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_23 :
    m9t05_07b_evBoxOk 4 ⟨1325, 1327, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_24 :
    m9t05_07b_evBoxOk 4 ⟨1327, 1329, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_25 :
    m9t05_07b_evBoxOk 4 ⟨1329, 1331, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_26 :
    m9t05_07b_evBoxOk 4 ⟨1331, 1333, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_27 :
    m9t05_07b_evBoxOk 4 ⟨1333, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_28 :
    m9t05_07b_evBoxOk 4 ⟨1335, 1337, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_29 :
    m9t05_07b_evBoxOk 4 ⟨1337, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_30 :
    m9t05_07b_evBoxOk 4 ⟨1339, 1341, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_31 :
    m9t05_07b_evBoxOk 4 ⟨1341, 1345, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_32 :
    m9t05_07b_evBoxOk 4 ⟨1345, 1349, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_33 :
    m9t05_07b_evBoxOk 4 ⟨1349, 1353, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_34 :
    m9t05_07b_evBoxOk 4 ⟨1353, 1357, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_35 :
    m9t05_07b_evBoxOk 4 ⟨1357, 1361, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_36 :
    m9t05_07b_evBoxOk 4 ⟨1361, 1365, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_37 :
    m9t05_07b_evBoxOk 4 ⟨1365, 1369, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_38 :
    m9t05_07b_evBoxOk 4 ⟨1369, 1373, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_39 :
    m9t05_07b_evBoxOk 4 ⟨1373, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_40 :
    m9t05_07b_evBoxOk 4 ⟨1377, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_41 :
    m9t05_07b_evBoxOk 4 ⟨1381, 1385, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_42 :
    m9t05_07b_evBoxOk 4 ⟨1385, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_43 :
    m9t05_07b_evBoxOk 4 ⟨1387, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_44 :
    m9t05_07b_evBoxOk 4 ⟨1389, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_45 :
    m9t05_07b_evBoxOk 4 ⟨1391, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_46 :
    m9t05_07b_evBoxOk 4 ⟨1393, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_47 :
    m9t05_07b_evBoxOk 4 ⟨1395, 1397, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_48 :
    m9t05_07b_evBoxOk 4 ⟨1397, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_49 :
    m9t05_07b_evBoxOk 4 ⟨1399, 1401, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_50 :
    m9t05_07b_evBoxOk 4 ⟨1401, 1403, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_51 :
    m9t05_07b_evBoxOk 4 ⟨1403, 1405, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_52 :
    m9t05_07b_evBoxOk 4 ⟨1405, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_53 :
    m9t05_07b_evBoxOk 4 ⟨1407, 1409, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_54 :
    m9t05_07b_evBoxOk 4 ⟨1409, 1411, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_55 :
    m9t05_07b_evBoxOk 4 ⟨1411, 1413, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_56 :
    m9t05_07b_evBoxOk 4 ⟨1413, 1415, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_57 :
    m9t05_07b_evBoxOk 4 ⟨1415, 1417, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_58 :
    m9t05_07b_evBoxOk 4 ⟨1417, 1419, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_59 :
    m9t05_07b_evBoxOk 4 ⟨1419, 1421, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_60 :
    m9t05_07b_evBoxOk 4 ⟨1421, 1422, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_61 :
    m9t05_07b_evBoxOk 4 ⟨1422, 1423, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_62 :
    m9t05_07b_evBoxOk 4 ⟨1423, 1424, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_63 :
    m9t05_07b_evBoxOk 4 ⟨1424, 1425, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_64 :
    m9t05_07b_evBoxOk 4 ⟨1425, 1426, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_65 :
    m9t05_07b_evBoxOk 4 ⟨1426, 1427, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_66 :
    m9t05_07b_evBoxOk 4 ⟨1427, 1428, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_67 :
    m9t05_07b_evBoxOk 4 ⟨1428, 1429, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_68 :
    m9t05_07b_evBoxOk 4 ⟨1429, 1430, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_69 :
    m9t05_07b_evBoxOk 4 ⟨1430, 1431, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_70 :
    m9t05_07b_evBoxOk 4 ⟨1431, 1432, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_71 :
    m9t05_07b_evBoxOk 4 ⟨1432, 1433, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_72 :
    m9t05_07b_evBoxOk 4 ⟨1433, 1434, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_73 :
    m9t05_07b_evBoxOk 4 ⟨717, 718, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_74 :
    m9t05_07b_evBoxOk 4 ⟨718, 719, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_75 :
    m9t05_07b_evBoxOk 4 ⟨719, 720, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_76 :
    m9t05_07b_evBoxOk 4 ⟨720, 721, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_77 :
    m9t05_07b_evBoxOk 4 ⟨721, 722, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_78 :
    m9t05_07b_evBoxOk 4 ⟨722, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_79 :
    m9t05_07b_evBoxOk 4 ⟨723, 724, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_80 :
    m9t05_07b_evBoxOk 4 ⟨724, 725, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_81 :
    m9t05_07b_evBoxOk 4 ⟨725, 726, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_82 :
    m9t05_07b_evBoxOk 4 ⟨726, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_83 :
    m9t05_07b_evBoxOk 4 ⟨727, 728, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_84 :
    m9t05_07b_evBoxOk 4 ⟨728, 729, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_85 :
    m9t05_07b_evBoxOk 4 ⟨729, 730, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_86 :
    m9t05_07b_evBoxOk 4 ⟨730, 731, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_87 :
    m9t05_07b_evBoxOk 4 ⟨731, 732, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_88 :
    m9t05_07b_evBoxOk 4 ⟨732, 733, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_89 :
    m9t05_07b_evBoxOk 4 ⟨733, 734, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_90 :
    m9t05_07b_evBoxOk 4 ⟨734, 735, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_91 :
    m9t05_07b_evBoxOk 4 ⟨735, 736, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_92 :
    m9t05_07b_evBoxOk 4 ⟨736, 737, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_93 :
    m9t05_07b_evBoxOk 4 ⟨737, 739, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_94 :
    m9t05_07b_evBoxOk 4 ⟨739, 741, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_95 :
    m9t05_07b_evBoxOk 4 ⟨741, 743, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_96 :
    m9t05_07b_evBoxOk 4 ⟨743, 745, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_97 :
    m9t05_07b_evBoxOk 4 ⟨745, 747, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_98 :
    m9t05_07b_evBoxOk 4 ⟨747, 749, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_99 :
    m9t05_07b_evBoxOk 4 ⟨749, 751, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_100 :
    m9t05_07b_evBoxOk 4 ⟨751, 753, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_101 :
    m9t05_07b_evBoxOk 4 ⟨753, 755, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_102 :
    m9t05_07b_evBoxOk 4 ⟨755, 757, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_103 :
    m9t05_07b_evBoxOk 4 ⟨757, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_104 :
    m9t05_07b_evBoxOk 4 ⟨759, 761, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_105 :
    m9t05_07b_evBoxOk 4 ⟨761, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_106 :
    m9t05_07b_evBoxOk 4 ⟨763, 765, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_107 :
    m9t05_07b_evBoxOk 4 ⟨765, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_108 :
    m9t05_07b_evBoxOk 4 ⟨767, 769, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_109 :
    m9t05_07b_evBoxOk 4 ⟨769, 771, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_110 :
    m9t05_07b_evBoxOk 4 ⟨771, 773, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_111 :
    m9t05_07b_evBoxOk 4 ⟨773, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_112 :
    m9t05_07b_evBoxOk 4 ⟨775, 777, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_113 :
    m9t05_07b_evBoxOk 4 ⟨777, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_114 :
    m9t05_07b_evBoxOk 4 ⟨779, 781, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_115 :
    m9t05_07b_evBoxOk 4 ⟨781, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_116 :
    m9t05_07b_evBoxOk 4 ⟨783, 785, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_117 :
    m9t05_07b_evBoxOk 4 ⟨785, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_118 :
    m9t05_07b_evBoxOk 4 ⟨787, 789, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_119 :
    m9t05_07b_evBoxOk 4 ⟨789, 791, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_120 :
    m9t05_07b_evBoxOk 4 ⟨791, 793, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_121 :
    m9t05_07b_evBoxOk 4 ⟨793, 795, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_122 :
    m9t05_07b_evBoxOk 4 ⟨795, 797, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_123 :
    m9t05_07b_evBoxOk 4 ⟨797, 799, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_124 :
    m9t05_07b_evBoxOk 4 ⟨799, 801, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_125 :
    m9t05_07b_evBoxOk 4 ⟨801, 803, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_126 :
    m9t05_07b_evBoxOk 4 ⟨803, 805, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_127 :
    m9t05_07b_evBoxOk 4 ⟨805, 807, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_128 :
    m9t05_07b_evBoxOk 4 ⟨807, 809, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_129 :
    m9t05_07b_evBoxOk 4 ⟨809, 811, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_130 :
    m9t05_07b_evBoxOk 4 ⟨811, 813, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_131 :
    m9t05_07b_evBoxOk 4 ⟨813, 815, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_132 :
    m9t05_07b_evBoxOk 4 ⟨815, 817, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_133 :
    m9t05_07b_evBoxOk 4 ⟨817, 819, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_134 :
    m9t05_07b_evBoxOk 4 ⟨819, 821, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_135 :
    m9t05_07b_evBoxOk 4 ⟨821, 823, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_136 :
    m9t05_07b_evBoxOk 4 ⟨823, 825, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_137 :
    m9t05_07b_evBoxOk 4 ⟨825, 827, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_138 :
    m9t05_07b_evBoxOk 4 ⟨827, 829, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_139 :
    m9t05_07b_evBoxOk 4 ⟨829, 831, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_140 :
    m9t05_07b_evBoxOk 4 ⟨831, 833, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_141 :
    m9t05_07b_evBoxOk 4 ⟨833, 834, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_142 :
    m9t05_07b_evBoxOk 4 ⟨834, 835, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_143 :
    m9t05_07b_evBoxOk 4 ⟨835, 836, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_144 :
    m9t05_07b_evBoxOk 4 ⟨836, 837, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_145 :
    m9t05_07b_evBoxOk 4 ⟨837, 838, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_146 :
    m9t05_07b_evBoxOk 4 ⟨838, 839, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_147 :
    m9t05_07b_evBoxOk 4 ⟨839, 840, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_148 :
    m9t05_07b_evBoxOk 4 ⟨840, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_149 :
    m9t05_07b_evBoxOk 4 ⟨841, 842, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_150 :
    m9t05_07b_evBoxOk 4 ⟨842, 843, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_151 :
    m9t05_07b_evBoxOk 4 ⟨843, 844, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_152 :
    m9t05_07b_evBoxOk 4 ⟨844, 845, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_153 :
    m9t05_07b_evBoxOk 4 ⟨845, 846, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_154 :
    m9t05_07b_evBoxOk 4 ⟨846, 847, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_155 :
    m9t05_07b_evBoxOk 4 ⟨847, 848, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_156 :
    m9t05_07b_evBoxOk 4 ⟨848, 849, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_157 :
    m9t05_07b_evBoxOk 4 ⟨849, 850, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_158 :
    m9t05_07b_evBoxOk 4 ⟨850, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_159 :
    m9t05_07b_evBoxOk 4 ⟨851, 852, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_160 :
    m9t05_07b_evBoxOk 4 ⟨852, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_161 :
    m9t05_07b_evBoxOk 4 ⟨853, 854, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_162 :
    m9t05_07b_evBoxOk 4 ⟨854, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_163 :
    m9t05_07b_evBoxOk 4 ⟨855, 856, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_164 :
    m9t05_07b_evBoxOk 4 ⟨856, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_165 :
    m9t05_07b_evBoxOk 4 ⟨857, 858, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_166 :
    m9t05_07b_evBoxOk 4 ⟨858, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_167 :
    m9t05_07b_evBoxOk 4 ⟨859, 860, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_168 :
    m9t05_07b_evBoxOk 4 ⟨860, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_169 :
    m9t05_07b_evBoxOk 4 ⟨861, 862, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_170 :
    m9t05_07b_evBoxOk 4 ⟨862, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_171 :
    m9t05_07b_evBoxOk 4 ⟨863, 864, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_172 :
    m9t05_07b_evBoxOk 4 ⟨432, 433, 64, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_173 :
    m9t05_07b_evBoxOk 4 ⟨433, 434, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_174 :
    m9t05_07b_evBoxOk 4 ⟨434, 435, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_175 :
    m9t05_07b_evBoxOk 4 ⟨435, 436, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_176 :
    m9t05_07b_evBoxOk 4 ⟨436, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_177 :
    m9t05_07b_evBoxOk 4 ⟨437, 438, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_178 :
    m9t05_07b_evBoxOk 4 ⟨438, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_179 :
    m9t05_07b_evBoxOk 4 ⟨439, 440, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_180 :
    m9t05_07b_evBoxOk 4 ⟨440, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_181 :
    m9t05_07b_evBoxOk 4 ⟨441, 442, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_182 :
    m9t05_07b_evBoxOk 4 ⟨442, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_183 :
    m9t05_07b_evBoxOk 4 ⟨443, 444, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_184 :
    m9t05_07b_evBoxOk 4 ⟨444, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_185 :
    m9t05_07b_evBoxOk 4 ⟨445, 446, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_186 :
    m9t05_07b_evBoxOk 4 ⟨446, 447, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_187 :
    m9t05_07b_evBoxOk 4 ⟨447, 448, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_188 :
    m9t05_07b_evBoxOk 4 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_189 :
    m9t05_07b_evBoxOk 4 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_190 :
    m9t05_07b_evBoxOk 4 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_191 :
    m9t05_07b_evBoxOk 4 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_192 :
    m9t05_07b_evBoxOk 4 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_193 :
    m9t05_07b_evBoxOk 4 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_194 :
    m9t05_07b_evBoxOk 4 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_195 :
    m9t05_07b_evBoxOk 4 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_196 :
    m9t05_07b_evBoxOk 4 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_197 :
    m9t05_07b_evBoxOk 4 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_198 :
    m9t05_07b_evBoxOk 4 ⟨458, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_199 :
    m9t05_07b_evBoxOk 4 ⟨459, 460, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_200 :
    m9t05_07b_evBoxOk 4 ⟨460, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_201 :
    m9t05_07b_evBoxOk 4 ⟨461, 462, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_202 :
    m9t05_07b_evBoxOk 4 ⟨462, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_203 :
    m9t05_07b_evBoxOk 4 ⟨463, 464, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_204 :
    m9t05_07b_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_205 :
    m9t05_07b_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_206 :
    m9t05_07b_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_207 :
    m9t05_07b_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_208 :
    m9t05_07b_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_209 :
    m9t05_07b_evBoxOk 4 ⟨469, 470, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_210 :
    m9t05_07b_evBoxOk 4 ⟨470, 471, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_211 :
    m9t05_07b_evBoxOk 4 ⟨942, 943, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_212 :
    m9t05_07b_evBoxOk 4 ⟨943, 944, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_213 :
    m9t05_07b_evBoxOk 4 ⟨944, 945, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_214 :
    m9t05_07b_evBoxOk 4 ⟨945, 946, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_215 :
    m9t05_07b_evBoxOk 4 ⟨946, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_216 :
    m9t05_07b_evBoxOk 4 ⟨947, 948, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_217 :
    m9t05_07b_evBoxOk 4 ⟨948, 949, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_218 :
    m9t05_07b_evBoxOk 4 ⟨949, 950, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_219 :
    m9t05_07b_evBoxOk 4 ⟨950, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_220 :
    m9t05_07b_evBoxOk 4 ⟨951, 952, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_221 :
    m9t05_07b_evBoxOk 4 ⟨952, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_222 :
    m9t05_07b_evBoxOk 4 ⟨953, 954, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_223 :
    m9t05_07b_evBoxOk 4 ⟨954, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_224 :
    m9t05_07b_evBoxOk 4 ⟨955, 956, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_225 :
    m9t05_07b_evBoxOk 4 ⟨956, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_226 :
    m9t05_07b_evBoxOk 4 ⟨957, 958, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_227 :
    m9t05_07b_evBoxOk 4 ⟨958, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_228 :
    m9t05_07b_evBoxOk 4 ⟨959, 960, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_229 :
    m9t05_07b_evBoxOk 4 ⟨960, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_230 :
    m9t05_07b_evBoxOk 4 ⟨961, 962, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_231 :
    m9t05_07b_evBoxOk 4 ⟨962, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_232 :
    m9t05_07b_evBoxOk 4 ⟨963, 964, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_233 :
    m9t05_07b_evBoxOk 4 ⟨964, 965, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_234 :
    m9t05_07b_evBoxOk 4 ⟨965, 966, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_235 :
    m9t05_07b_evBoxOk 4 ⟨966, 967, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_236 :
    m9t05_07b_evBoxOk 4 ⟨967, 968, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_237 :
    m9t05_07b_evBoxOk 4 ⟨968, 969, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_238 :
    m9t05_07b_evBoxOk 4 ⟨969, 970, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_239 :
    m9t05_07b_evBoxOk 4 ⟨970, 971, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_240 :
    m9t05_07b_evBoxOk 4 ⟨971, 972, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_241 :
    m9t05_07b_evBoxOk 4 ⟨972, 973, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_242 :
    m9t05_07b_evBoxOk 4 ⟨973, 974, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_243 :
    m9t05_07b_evBoxOk 4 ⟨974, 975, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_244 :
    m9t05_07b_evBoxOk 4 ⟨975, 976, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_245 :
    m9t05_07b_evBoxOk 4 ⟨976, 977, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_246 :
    m9t05_07b_evBoxOk 4 ⟨977, 978, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_247 :
    m9t05_07b_evBoxOk 4 ⟨978, 979, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_248 :
    m9t05_07b_evBoxOk 4 ⟨979, 980, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_249 :
    m9t05_07b_evBoxOk 4 ⟨980, 981, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_250 :
    m9t05_07b_evBoxOk 4 ⟨981, 982, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_251 :
    m9t05_07b_evBoxOk 4 ⟨982, 983, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_252 :
    m9t05_07b_evBoxOk 4 ⟨983, 984, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_253 :
    m9t05_07b_evBoxOk 4 ⟨984, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_254 :
    m9t05_07b_evBoxOk 4 ⟨985, 986, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_255 :
    m9t05_07b_evBoxOk 4 ⟨986, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_256 :
    m9t05_07b_evBoxOk 4 ⟨987, 988, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_257 :
    m9t05_07b_evBoxOk 4 ⟨988, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_258 :
    m9t05_07b_evBoxOk 4 ⟨989, 990, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_259 :
    m9t05_07b_evBoxOk 4 ⟨990, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_260 :
    m9t05_07b_evBoxOk 4 ⟨991, 992, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_261 :
    m9t05_07b_evBoxOk 4 ⟨992, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_262 :
    m9t05_07b_evBoxOk 4 ⟨993, 994, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_263 :
    m9t05_07b_evBoxOk 4 ⟨994, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_264 :
    m9t05_07b_evBoxOk 4 ⟨995, 996, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_265 :
    m9t05_07b_evBoxOk 4 ⟨996, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_266 :
    m9t05_07b_evBoxOk 4 ⟨997, 998, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_267 :
    m9t05_07b_evBoxOk 4 ⟨998, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_268 :
    m9t05_07b_evBoxOk 4 ⟨999, 1000, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_269 :
    m9t05_07b_evBoxOk 4 ⟨1000, 1001, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_270 :
    m9t05_07b_evBoxOk 4 ⟨1001, 1003, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_271 :
    m9t05_07b_evBoxOk 4 ⟨1003, 1005, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_272 :
    m9t05_07b_evBoxOk 4 ⟨1005, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_273 :
    m9t05_07b_evBoxOk 4 ⟨1007, 1009, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_274 :
    m9t05_07b_evBoxOk 4 ⟨1009, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_275 :
    m9t05_07b_evBoxOk 4 ⟨1011, 1013, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_276 :
    m9t05_07b_evBoxOk 4 ⟨1013, 1015, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_277 :
    m9t05_07b_evBoxOk 4 ⟨1015, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_278 :
    m9t05_07b_evBoxOk 4 ⟨1017, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_279 :
    m9t05_07b_evBoxOk 4 ⟨1019, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_280 :
    m9t05_07b_evBoxOk 4 ⟨1021, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_281 :
    m9t05_07b_evBoxOk 4 ⟨1023, 1025, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_282 :
    m9t05_07b_evBoxOk 4 ⟨1025, 1027, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_283 :
    m9t05_07b_evBoxOk 4 ⟨1027, 1029, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_284 :
    m9t05_07b_evBoxOk 4 ⟨1029, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_285 :
    m9t05_07b_evBoxOk 4 ⟨1031, 1033, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_286 :
    m9t05_07b_evBoxOk 4 ⟨1033, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_287 :
    m9t05_07b_evBoxOk 4 ⟨1035, 1037, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_288 :
    m9t05_07b_evBoxOk 4 ⟨1037, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_289 :
    m9t05_07b_evBoxOk 4 ⟨1039, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_290 :
    m9t05_07b_evBoxOk 4 ⟨1041, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_291 :
    m9t05_07b_evBoxOk 4 ⟨1043, 1045, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_292 :
    m9t05_07b_evBoxOk 4 ⟨1045, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_293 :
    m9t05_07b_evBoxOk 4 ⟨1047, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_294 :
    m9t05_07b_evBoxOk 4 ⟨1049, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_295 :
    m9t05_07b_evBoxOk 4 ⟨1051, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_296 :
    m9t05_07b_evBoxOk 4 ⟨1053, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_297 :
    m9t05_07b_evBoxOk 4 ⟨1055, 1059, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_298 :
    m9t05_07b_evBoxOk 4 ⟨1059, 1063, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_299 :
    m9t05_07b_evBoxOk 4 ⟨1063, 1067, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_300 :
    m9t05_07b_evBoxOk 4 ⟨1067, 1071, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_301 :
    m9t05_07b_evBoxOk 4 ⟨1071, 1075, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_302 :
    m9t05_07b_evBoxOk 4 ⟨1075, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_303 :
    m9t05_07b_evBoxOk 4 ⟨1079, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_304 :
    m9t05_07b_evBoxOk 4 ⟨1083, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_305 :
    m9t05_07b_evBoxOk 4 ⟨1087, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_306 :
    m9t05_07b_evBoxOk 4 ⟨1091, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_307 :
    m9t05_07b_evBoxOk 4 ⟨1095, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_308 :
    m9t05_07b_evBoxOk 4 ⟨1099, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_309 :
    m9t05_07b_evBoxOk 4 ⟨1103, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_310 :
    m9t05_07b_evBoxOk 4 ⟨1107, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_311 :
    m9t05_07b_evBoxOk 4 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_312 :
    m9t05_07b_evBoxOk 4 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_313 :
    m9t05_07b_evBoxOk 4 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_314 :
    m9t05_07b_evBoxOk 4 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_315 :
    m9t05_07b_evBoxOk 4 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_316 :
    m9t05_07b_evBoxOk 4 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_317 :
    m9t05_07b_evBoxOk 4 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_318 :
    m9t05_07b_evBoxOk 4 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_319 :
    m9t05_07b_evBoxOk 4 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_320 :
    m9t05_07b_evBoxOk 4 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_321 :
    m9t05_07b_evBoxOk 4 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_322 :
    m9t05_07b_evBoxOk 4 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_323 :
    m9t05_07b_evBoxOk 4 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_324 :
    m9t05_07b_evBoxOk 4 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_325 :
    m9t05_07b_evBoxOk 4 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_326 :
    m9t05_07b_evBoxOk 4 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_327 :
    m9t05_07b_evBoxOk 4 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_328 :
    m9t05_07b_evBoxOk 4 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_329 :
    m9t05_07b_evBoxOk 4 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_330 :
    m9t05_07b_evBoxOk 4 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_331 :
    m9t05_07b_evBoxOk 4 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_332 :
    m9t05_07b_evBoxOk 4 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_333 :
    m9t05_07b_evBoxOk 4 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_334 :
    m9t05_07b_evBoxOk 4 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_335 :
    m9t05_07b_evBoxOk 4 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_336 :
    m9t05_07b_evBoxOk 4 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_337 :
    m9t05_07b_evBoxOk 4 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_338 :
    m9t05_07b_evBoxOk 4 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_339 :
    m9t05_07b_evBoxOk 4 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_340 :
    m9t05_07b_evBoxOk 4 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_341 :
    m9t05_07b_evBoxOk 4 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_342 :
    m9t05_07b_evBoxOk 4 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_343 :
    m9t05_07b_evBoxOk 4 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_344 :
    m9t05_07b_evBoxOk 4 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_345 :
    m9t05_07b_evBoxOk 4 ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_346 :
    m9t05_07b_evBoxOk 4 ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_347 :
    m9t05_07b_evBoxOk 4 ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_348 :
    m9t05_07b_evBoxOk 4 ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_349 :
    m9t05_07b_evBoxOk 4 ⟨1263, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_350 :
    m9t05_07b_evBoxOk 4 ⟨1267, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_351 :
    m9t05_07b_evBoxOk 4 ⟨1271, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_352 :
    m9t05_07b_evBoxOk 4 ⟨1275, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_353 :
    m9t05_07b_evBoxOk 4 ⟨1279, 1283, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_354 :
    m9t05_07b_evBoxOk 4 ⟨1283, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_355 :
    m9t05_07b_evBoxOk 4 ⟨1287, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_356 :
    m9t05_07b_evBoxOk 4 ⟨1291, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_357 :
    m9t05_07b_evBoxOk 4 ⟨1295, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_358 :
    m9t05_07b_evBoxOk 4 ⟨1299, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_359 :
    m9t05_07b_evBoxOk 4 ⟨1303, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_360 :
    m9t05_07b_evBoxOk 4 ⟨1307, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_361 :
    m9t05_07b_evBoxOk 4 ⟨1311, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_362 :
    m9t05_07b_evBoxOk 4 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_363 :
    m9t05_07b_evBoxOk 4 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_364 :
    m9t05_07b_evBoxOk 4 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_365 :
    m9t05_07b_evBoxOk 4 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_366 :
    m9t05_07b_evBoxOk 4 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_367 :
    m9t05_07b_evBoxOk 4 ⟨1335, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_368 :
    m9t05_07b_evBoxOk 4 ⟨1339, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_369 :
    m9t05_07b_evBoxOk 4 ⟨1343, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_370 :
    m9t05_07b_evBoxOk 4 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_371 :
    m9t05_07b_evBoxOk 4 ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_372 :
    m9t05_07b_evBoxOk 4 ⟨1355, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_373 :
    m9t05_07b_evBoxOk 4 ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_374 :
    m9t05_07b_evBoxOk 4 ⟨1363, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_375 :
    m9t05_07b_evBoxOk 4 ⟨1367, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_376 :
    m9t05_07b_evBoxOk 4 ⟨1371, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_377 :
    m9t05_07b_evBoxOk 4 ⟨1375, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_378 :
    m9t05_07b_evBoxOk 4 ⟨1379, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_379 :
    m9t05_07b_evBoxOk 4 ⟨1383, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_380 :
    m9t05_07b_evBoxOk 4 ⟨1387, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_381 :
    m9t05_07b_evBoxOk 4 ⟨1391, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_382 :
    m9t05_07b_evBoxOk 4 ⟨1395, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_383 :
    m9t05_07b_evBoxOk 4 ⟨1399, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_384 :
    m9t05_07b_evBoxOk 4 ⟨1403, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_385 :
    m9t05_07b_evBoxOk 4 ⟨1407, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_386 :
    m9t05_07b_evBoxOk 4 ⟨1411, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_387 :
    m9t05_07b_evBoxOk 4 ⟨1415, 1419, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_388 :
    m9t05_07b_evBoxOk 4 ⟨1419, 1423, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_389 :
    m9t05_07b_evBoxOk 4 ⟨1423, 1427, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_390 :
    m9t05_07b_evBoxOk 4 ⟨1427, 1431, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_391 :
    m9t05_07b_evBoxOk 4 ⟨1431, 1435, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_392 :
    m9t05_07b_evBoxOk 4 ⟨1435, 1439, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_393 :
    m9t05_07b_evBoxOk 4 ⟨1439, 1443, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_394 :
    m9t05_07b_evBoxOk 4 ⟨1443, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_395 :
    m9t05_07b_evBoxOk 4 ⟨1447, 1451, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_396 :
    m9t05_07b_evBoxOk 4 ⟨1451, 1459, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_397 :
    m9t05_07b_evBoxOk 4 ⟨1459, 1467, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_398 :
    m9t05_07b_evBoxOk 4 ⟨1467, 1475, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_399 :
    m9t05_07b_evBoxOk 4 ⟨1475, 1483, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_400 :
    m9t05_07b_evBoxOk 4 ⟨1483, 1491, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_401 :
    m9t05_07b_evBoxOk 4 ⟨1491, 1499, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_402 :
    m9t05_07b_evBoxOk 4 ⟨1499, 1507, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_403 :
    m9t05_07b_evBoxOk 4 ⟨1507, 1515, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_404 :
    m9t05_07b_evBoxOk 4 ⟨1515, 1523, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_405 :
    m9t05_07b_evBoxOk 4 ⟨1523, 1531, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_406 :
    m9t05_07b_evBoxOk 4 ⟨1531, 1539, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_407 :
    m9t05_07b_evBoxOk 4 ⟨1539, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_408 :
    m9t05_07b_evBoxOk 4 ⟨1547, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_409 :
    m9t05_07b_evBoxOk 4 ⟨1555, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_410 :
    m9t05_07b_evBoxOk 4 ⟨1563, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_411 :
    m9t05_07b_evBoxOk 4 ⟨1571, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_412 :
    m9t05_07b_evBoxOk 4 ⟨1579, 1587, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_413 :
    m9t05_07b_evBoxOk 4 ⟨1587, 1595, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_414 :
    m9t05_07b_evBoxOk 4 ⟨1595, 1603, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_415 :
    m9t05_07b_evBoxOk 4 ⟨1603, 1611, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_416 :
    m9t05_07b_evBoxOk 4 ⟨1611, 1619, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_417 :
    m9t05_07b_evBoxOk 4 ⟨1619, 1635, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_418 :
    m9t05_07b_evBoxOk 4 ⟨1635, 1651, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_419 :
    m9t05_07b_evBoxOk 4 ⟨1651, 1667, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_420 :
    m9t05_07b_evBoxOk 4 ⟨1667, 1683, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_421 :
    m9t05_07b_evBoxOk 4 ⟨1683, 1699, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_422 :
    m9t05_07b_evBoxOk 4 ⟨1699, 1715, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_423 :
    m9t05_07b_evBoxOk 4 ⟨1715, 1731, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_424 :
    m9t05_07b_evBoxOk 4 ⟨1731, 1747, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_425 :
    m9t05_07b_evBoxOk 4 ⟨1747, 1763, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_426 :
    m9t05_07b_evBoxOk 4 ⟨1763, 1779, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_427 :
    m9t05_07b_evBoxOk 4 ⟨1779, 1795, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_428 :
    m9t05_07b_evBoxOk 4 ⟨1795, 1811, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_429 :
    m9t05_07b_evBoxOk 4 ⟨1811, 1827, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_430 :
    m9t05_07b_evBoxOk 4 ⟨1827, 1843, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_431 :
    m9t05_07b_evBoxOk 4 ⟨1843, 1859, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_432 :
    m9t05_07b_evBoxOk 4 ⟨1859, 1875, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_433 :
    m9t05_07b_evBoxOk 4 ⟨1875, 1891, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_434 :
    m9t05_07b_evBoxOk 4 ⟨1891, 1923, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_435 :
    m9t05_07b_evBoxOk 4 ⟨1923, 1955, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_436 :
    m9t05_07b_evBoxOk 4 ⟨1955, 1987, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_437 :
    m9t05_07b_evBoxOk 4 ⟨1987, 2019, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_438 :
    m9t05_07b_evBoxOk 4 ⟨2019, 2051, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_439 :
    m9t05_07b_evBoxOk 4 ⟨2051, 2083, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_440 :
    m9t05_07b_evBoxOk 4 ⟨2083, 2115, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_441 :
    m9t05_07b_evBoxOk 4 ⟨2115, 2147, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_442 :
    m9t05_07b_evBoxOk 4 ⟨2147, 2179, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_443 :
    m9t05_07b_evBoxOk 4 ⟨2179, 2211, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_444 :
    m9t05_07b_evBoxOk 4 ⟨2211, 2243, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_445 :
    m9t05_07b_evBoxOk 4 ⟨2243, 2275, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_446 :
    m9t05_07b_evBoxOk 4 ⟨2275, 2307, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_447 :
    m9t05_07b_evBoxOk 4 ⟨2307, 2339, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_448 :
    m9t05_07b_evBoxOk 4 ⟨2339, 2371, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_449 :
    m9t05_07b_evBoxOk 4 ⟨2371, 2435, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_450 :
    m9t05_07b_evBoxOk 4 ⟨2435, 2499, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_451 :
    m9t05_07b_evBoxOk 4 ⟨2499, 2563, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_452 :
    m9t05_07b_evBoxOk 4 ⟨2563, 2627, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_453 :
    m9t05_07b_evBoxOk 4 ⟨2627, 2691, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_454 :
    m9t05_07b_evBoxOk 4 ⟨2691, 2755, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_455 :
    m9t05_07b_evBoxOk 4 ⟨2755, 2819, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_456 :
    m9t05_07b_evBoxOk 4 ⟨2819, 2883, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_457 :
    m9t05_07b_evBoxOk 4 ⟨2883, 2947, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_458 :
    m9t05_07b_evBoxOk 4 ⟨2947, 3011, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_459 :
    m9t05_07b_evBoxOk 4 ⟨3011, 3075, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_460 :
    m9t05_07b_evBoxOk 4 ⟨3075, 3139, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_461 :
    m9t05_07b_evBoxOk 4 ⟨3139, 3203, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_462 :
    m9t05_07b_evBoxOk 4 ⟨3203, 3267, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_463 :
    m9t05_07b_evBoxOk 4 ⟨3267, 3395, 128, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_464 :
    m9t05_07b_evBoxOk 4 ⟨3395, 3523, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_465 :
    m9t05_07b_evBoxOk 4 ⟨3523, 3651, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_466 :
    m9t05_07b_evBoxOk 4 ⟨3651, 3779, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_467 :
    m9t05_07b_evBoxOk 4 ⟨3779, 3907, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_468 :
    m9t05_07b_evBoxOk 4 ⟨3907, 4035, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_469 :
    m9t05_07b_evBoxOk 4 ⟨4035, 4163, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_470 :
    m9t05_07b_evBoxOk 4 ⟨4163, 4291, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_471 :
    m9t05_07b_evBoxOk 4 ⟨4291, 4419, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_472 :
    m9t05_07b_evBoxOk 4 ⟨4419, 4547, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_473 :
    m9t05_07b_evBoxOk 4 ⟨4547, 4675, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_474 :
    m9t05_07b_evBoxOk 4 ⟨4675, 4803, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_475 :
    m9t05_07b_evBoxOk 4 ⟨4803, 4931, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_476 :
    m9t05_07b_evBoxOk 4 ⟨4931, 5059, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_477 :
    m9t05_07b_evBoxOk 4 ⟨5059, 5187, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_478 :
    m9t05_07b_evBoxOk 4 ⟨5187, 5315, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_479 :
    m9t05_07b_evBoxOk 4 ⟨5315, 5443, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_480 :
    m9t05_07b_evBoxOk 4 ⟨5443, 5699, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_481 :
    m9t05_07b_evBoxOk 4 ⟨11398, 11843, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_482 :
    m9t05_07b_evBoxOk 4 ⟨11843, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_07b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      1421 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      5 1 (m9t05_07b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_59 <|
  hr
private theorem m9t05_07b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      791 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      1421 256 (m9t05_07b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_119 <|
  hr
private theorem m9t05_07b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      440 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      791 128 (m9t05_07b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_179 <|
  hr
private theorem m9t05_07b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      971 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      440 64 (m9t05_07b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_239 <|
  hr
private theorem m9t05_07b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      1067 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      971 128 (m9t05_07b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_299 <|
  hr
private theorem m9t05_07b_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      1307 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      1067 128 (m9t05_07b_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_359 <|
  hr
private theorem m9t05_07b_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      1667 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      1307 128 (m9t05_07b_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_419 <|
  hr
private theorem m9t05_07b_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      5443 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      1667 128 (m9t05_07b_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_479 <|
  hr
private theorem m9t05_07b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      5443 128 m9t05_07b_ev4_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_ev4_482 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t05_07b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_m11 m9t05_07b_m12 m9t05_07b_m22
      m9t05_07b_m11Col m9t05_07b_m12Col m9t05_07b_m22Col
      m9t05_07b_hsI m9t05_07b_hσI m9t05_07b_heI
      4 48 1
      5 1 m9t05_07b_ev4_boxes = true :=
  m9t05_07b_ev4_ok_s0 <|
  m9t05_07b_ev4_ok_s1 <|
  m9t05_07b_ev4_ok_s2 <|
  m9t05_07b_ev4_ok_s3 <|
  m9t05_07b_ev4_ok_s4 <|
  m9t05_07b_ev4_ok_s5 <|
  m9t05_07b_ev4_ok_s6 <|
  m9t05_07b_ev4_ok_s7 <|
  m9t05_07b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
