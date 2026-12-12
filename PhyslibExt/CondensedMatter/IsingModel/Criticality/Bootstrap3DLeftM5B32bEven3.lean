/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B32bCore

/-!
# Mixed Even Chunk 3 for `[0.5105,0.512]x[1.3125,1.315]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m5b_32b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_32b_ev6_0 :
    m5b_32b_evBoxOk 6 ⟨896, 897, 128, 21, 7, 2⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_1 :
    m5b_32b_evBoxOk 6 ⟨897, 899, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_2 :
    m5b_32b_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_3 :
    m5b_32b_evBoxOk 6 ⟨901, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_4 :
    m5b_32b_evBoxOk 6 ⟨905, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_5 :
    m5b_32b_evBoxOk 6 ⟨909, 913, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_6 :
    m5b_32b_evBoxOk 6 ⟨913, 917, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_7 :
    m5b_32b_evBoxOk 6 ⟨917, 921, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_8 :
    m5b_32b_evBoxOk 6 ⟨921, 929, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_9 :
    m5b_32b_evBoxOk 6 ⟨929, 937, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_10 :
    m5b_32b_evBoxOk 6 ⟨937, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_11 :
    m5b_32b_evBoxOk 6 ⟨945, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_12 :
    m5b_32b_evBoxOk 6 ⟨953, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_13 :
    m5b_32b_evBoxOk 6 ⟨961, 969, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_14 :
    m5b_32b_evBoxOk 6 ⟨969, 977, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_15 :
    m5b_32b_evBoxOk 6 ⟨977, 985, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_16 :
    m5b_32b_evBoxOk 6 ⟨985, 993, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_17 :
    m5b_32b_evBoxOk 6 ⟨993, 1001, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_18 :
    m5b_32b_evBoxOk 6 ⟨1001, 1009, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_19 :
    m5b_32b_evBoxOk 6 ⟨1009, 1017, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_20 :
    m5b_32b_evBoxOk 6 ⟨1017, 1025, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_21 :
    m5b_32b_evBoxOk 6 ⟨1025, 1033, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_22 :
    m5b_32b_evBoxOk 6 ⟨1033, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_23 :
    m5b_32b_evBoxOk 6 ⟨1041, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_24 :
    m5b_32b_evBoxOk 6 ⟨1049, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_25 :
    m5b_32b_evBoxOk 6 ⟨1057, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_26 :
    m5b_32b_evBoxOk 6 ⟨1065, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_27 :
    m5b_32b_evBoxOk 6 ⟨1073, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_28 :
    m5b_32b_evBoxOk 6 ⟨1081, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_29 :
    m5b_32b_evBoxOk 6 ⟨1089, 1097, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_30 :
    m5b_32b_evBoxOk 6 ⟨1097, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_31 :
    m5b_32b_evBoxOk 6 ⟨1105, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_32 :
    m5b_32b_evBoxOk 6 ⟨1113, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_33 :
    m5b_32b_evBoxOk 6 ⟨1121, 1129, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_34 :
    m5b_32b_evBoxOk 6 ⟨1129, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_35 :
    m5b_32b_evBoxOk 6 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_36 :
    m5b_32b_evBoxOk 6 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_37 :
    m5b_32b_evBoxOk 6 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_38 :
    m5b_32b_evBoxOk 6 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_39 :
    m5b_32b_evBoxOk 6 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_40 :
    m5b_32b_evBoxOk 6 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_41 :
    m5b_32b_evBoxOk 6 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_42 :
    m5b_32b_evBoxOk 6 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_43 :
    m5b_32b_evBoxOk 6 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_44 :
    m5b_32b_evBoxOk 6 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_45 :
    m5b_32b_evBoxOk 6 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_46 :
    m5b_32b_evBoxOk 6 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_47 :
    m5b_32b_evBoxOk 6 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_48 :
    m5b_32b_evBoxOk 6 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_49 :
    m5b_32b_evBoxOk 6 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_50 :
    m5b_32b_evBoxOk 6 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_51 :
    m5b_32b_evBoxOk 6 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_52 :
    m5b_32b_evBoxOk 6 ⟨1201, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_53 :
    m5b_32b_evBoxOk 6 ⟨1205, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_54 :
    m5b_32b_evBoxOk 6 ⟨1209, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_55 :
    m5b_32b_evBoxOk 6 ⟨1213, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_56 :
    m5b_32b_evBoxOk 6 ⟨1217, 1221, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_57 :
    m5b_32b_evBoxOk 6 ⟨1221, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_58 :
    m5b_32b_evBoxOk 6 ⟨1225, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_59 :
    m5b_32b_evBoxOk 6 ⟨1229, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_60 :
    m5b_32b_evBoxOk 6 ⟨1233, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_61 :
    m5b_32b_evBoxOk 6 ⟨1237, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_62 :
    m5b_32b_evBoxOk 6 ⟨1241, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_63 :
    m5b_32b_evBoxOk 6 ⟨1245, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_64 :
    m5b_32b_evBoxOk 6 ⟨1249, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_65 :
    m5b_32b_evBoxOk 6 ⟨1253, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_66 :
    m5b_32b_evBoxOk 6 ⟨1257, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_67 :
    m5b_32b_evBoxOk 6 ⟨1261, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_68 :
    m5b_32b_evBoxOk 6 ⟨1265, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_69 :
    m5b_32b_evBoxOk 6 ⟨1269, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_70 :
    m5b_32b_evBoxOk 6 ⟨1273, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_71 :
    m5b_32b_evBoxOk 6 ⟨1277, 1281, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_72 :
    m5b_32b_evBoxOk 6 ⟨1281, 1285, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_73 :
    m5b_32b_evBoxOk 6 ⟨1285, 1289, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_74 :
    m5b_32b_evBoxOk 6 ⟨1289, 1293, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_75 :
    m5b_32b_evBoxOk 6 ⟨1293, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_76 :
    m5b_32b_evBoxOk 6 ⟨1297, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_77 :
    m5b_32b_evBoxOk 6 ⟨1301, 1305, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_78 :
    m5b_32b_evBoxOk 6 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_79 :
    m5b_32b_evBoxOk 6 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_80 :
    m5b_32b_evBoxOk 6 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_81 :
    m5b_32b_evBoxOk 6 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_82 :
    m5b_32b_evBoxOk 6 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_83 :
    m5b_32b_evBoxOk 6 ⟨1325, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_84 :
    m5b_32b_evBoxOk 6 ⟨1329, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_85 :
    m5b_32b_evBoxOk 6 ⟨1333, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_86 :
    m5b_32b_evBoxOk 6 ⟨1337, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_87 :
    m5b_32b_evBoxOk 6 ⟨1341, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_88 :
    m5b_32b_evBoxOk 6 ⟨1345, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_89 :
    m5b_32b_evBoxOk 6 ⟨1349, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_90 :
    m5b_32b_evBoxOk 6 ⟨1353, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_91 :
    m5b_32b_evBoxOk 6 ⟨1357, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_92 :
    m5b_32b_evBoxOk 6 ⟨1361, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_93 :
    m5b_32b_evBoxOk 6 ⟨1365, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_94 :
    m5b_32b_evBoxOk 6 ⟨1369, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_95 :
    m5b_32b_evBoxOk 6 ⟨1373, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_96 :
    m5b_32b_evBoxOk 6 ⟨1377, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_97 :
    m5b_32b_evBoxOk 6 ⟨1381, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_98 :
    m5b_32b_evBoxOk 6 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_99 :
    m5b_32b_evBoxOk 6 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_100 :
    m5b_32b_evBoxOk 6 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_101 :
    m5b_32b_evBoxOk 6 ⟨1397, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_102 :
    m5b_32b_evBoxOk 6 ⟨1401, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_103 :
    m5b_32b_evBoxOk 6 ⟨1405, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_104 :
    m5b_32b_evBoxOk 6 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_105 :
    m5b_32b_evBoxOk 6 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_106 :
    m5b_32b_evBoxOk 6 ⟨1417, 1421, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_107 :
    m5b_32b_evBoxOk 6 ⟨1421, 1425, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_108 :
    m5b_32b_evBoxOk 6 ⟨1425, 1433, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_109 :
    m5b_32b_evBoxOk 6 ⟨1433, 1441, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_110 :
    m5b_32b_evBoxOk 6 ⟨1441, 1449, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_111 :
    m5b_32b_evBoxOk 6 ⟨1449, 1457, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_112 :
    m5b_32b_evBoxOk 6 ⟨1457, 1465, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_113 :
    m5b_32b_evBoxOk 6 ⟨1465, 1473, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_114 :
    m5b_32b_evBoxOk 6 ⟨1473, 1481, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_115 :
    m5b_32b_evBoxOk 6 ⟨1481, 1489, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_116 :
    m5b_32b_evBoxOk 6 ⟨1489, 1497, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_117 :
    m5b_32b_evBoxOk 6 ⟨1497, 1505, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_118 :
    m5b_32b_evBoxOk 6 ⟨1505, 1513, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_119 :
    m5b_32b_evBoxOk 6 ⟨1513, 1521, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_120 :
    m5b_32b_evBoxOk 6 ⟨1521, 1529, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_121 :
    m5b_32b_evBoxOk 6 ⟨1529, 1537, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_122 :
    m5b_32b_evBoxOk 6 ⟨1537, 1545, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_123 :
    m5b_32b_evBoxOk 6 ⟨1545, 1553, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_124 :
    m5b_32b_evBoxOk 6 ⟨1553, 1561, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_125 :
    m5b_32b_evBoxOk 6 ⟨1561, 1569, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_126 :
    m5b_32b_evBoxOk 6 ⟨1569, 1577, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_127 :
    m5b_32b_evBoxOk 6 ⟨1577, 1585, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_128 :
    m5b_32b_evBoxOk 6 ⟨1585, 1593, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_129 :
    m5b_32b_evBoxOk 6 ⟨1593, 1601, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_130 :
    m5b_32b_evBoxOk 6 ⟨1601, 1609, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_131 :
    m5b_32b_evBoxOk 6 ⟨1609, 1625, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_132 :
    m5b_32b_evBoxOk 6 ⟨1625, 1641, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_133 :
    m5b_32b_evBoxOk 6 ⟨1641, 1657, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_134 :
    m5b_32b_evBoxOk 6 ⟨1657, 1673, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_135 :
    m5b_32b_evBoxOk 6 ⟨1673, 1689, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_136 :
    m5b_32b_evBoxOk 6 ⟨1689, 1705, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_137 :
    m5b_32b_evBoxOk 6 ⟨1705, 1721, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_138 :
    m5b_32b_evBoxOk 6 ⟨1721, 1737, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_139 :
    m5b_32b_evBoxOk 6 ⟨1737, 1753, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_140 :
    m5b_32b_evBoxOk 6 ⟨1753, 1769, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_141 :
    m5b_32b_evBoxOk 6 ⟨1769, 1785, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_142 :
    m5b_32b_evBoxOk 6 ⟨1785, 1801, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_143 :
    m5b_32b_evBoxOk 6 ⟨1801, 1817, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_144 :
    m5b_32b_evBoxOk 6 ⟨1817, 1833, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_145 :
    m5b_32b_evBoxOk 6 ⟨1833, 1849, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_146 :
    m5b_32b_evBoxOk 6 ⟨1849, 1865, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_147 :
    m5b_32b_evBoxOk 6 ⟨1865, 1881, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_148 :
    m5b_32b_evBoxOk 6 ⟨1881, 1897, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_149 :
    m5b_32b_evBoxOk 6 ⟨1897, 1913, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_150 :
    m5b_32b_evBoxOk 6 ⟨1913, 1945, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_151 :
    m5b_32b_evBoxOk 6 ⟨1945, 1977, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_152 :
    m5b_32b_evBoxOk 6 ⟨1977, 2009, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_153 :
    m5b_32b_evBoxOk 6 ⟨2009, 2041, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_154 :
    m5b_32b_evBoxOk 6 ⟨2041, 2073, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_155 :
    m5b_32b_evBoxOk 6 ⟨2073, 2105, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_156 :
    m5b_32b_evBoxOk 6 ⟨2105, 2137, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_157 :
    m5b_32b_evBoxOk 6 ⟨2137, 2169, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_158 :
    m5b_32b_evBoxOk 6 ⟨2169, 2201, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_159 :
    m5b_32b_evBoxOk 6 ⟨2201, 2233, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_160 :
    m5b_32b_evBoxOk 6 ⟨2233, 2265, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_161 :
    m5b_32b_evBoxOk 6 ⟨2265, 2297, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_162 :
    m5b_32b_evBoxOk 6 ⟨2297, 2329, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_163 :
    m5b_32b_evBoxOk 6 ⟨2329, 2361, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_164 :
    m5b_32b_evBoxOk 6 ⟨2361, 2393, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_165 :
    m5b_32b_evBoxOk 6 ⟨2393, 2425, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_166 :
    m5b_32b_evBoxOk 6 ⟨2425, 2457, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_167 :
    m5b_32b_evBoxOk 6 ⟨2457, 2521, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_168 :
    m5b_32b_evBoxOk 6 ⟨2521, 2585, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_169 :
    m5b_32b_evBoxOk 6 ⟨2585, 2649, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_170 :
    m5b_32b_evBoxOk 6 ⟨2649, 2713, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_171 :
    m5b_32b_evBoxOk 6 ⟨2713, 2777, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_172 :
    m5b_32b_evBoxOk 6 ⟨2777, 2841, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_173 :
    m5b_32b_evBoxOk 6 ⟨2841, 2905, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_174 :
    m5b_32b_evBoxOk 6 ⟨2905, 2969, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_175 :
    m5b_32b_evBoxOk 6 ⟨2969, 3033, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_176 :
    m5b_32b_evBoxOk 6 ⟨3033, 3097, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_177 :
    m5b_32b_evBoxOk 6 ⟨3097, 3161, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_178 :
    m5b_32b_evBoxOk 6 ⟨3161, 3225, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_179 :
    m5b_32b_evBoxOk 6 ⟨3225, 3289, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_180 :
    m5b_32b_evBoxOk 6 ⟨3289, 3353, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_181 :
    m5b_32b_evBoxOk 6 ⟨3353, 3417, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_182 :
    m5b_32b_evBoxOk 6 ⟨3417, 3481, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_183 :
    m5b_32b_evBoxOk 6 ⟨3481, 3545, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_184 :
    m5b_32b_evBoxOk 6 ⟨3545, 3609, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_185 :
    m5b_32b_evBoxOk 6 ⟨3609, 3737, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_186 :
    m5b_32b_evBoxOk 6 ⟨3737, 3865, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_187 :
    m5b_32b_evBoxOk 6 ⟨3865, 3993, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_188 :
    m5b_32b_evBoxOk 6 ⟨3993, 4121, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_189 :
    m5b_32b_evBoxOk 6 ⟨4121, 4249, 128, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_190 :
    m5b_32b_evBoxOk 6 ⟨4249, 4377, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_191 :
    m5b_32b_evBoxOk 6 ⟨4377, 4505, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_192 :
    m5b_32b_evBoxOk 6 ⟨4505, 4633, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_193 :
    m5b_32b_evBoxOk 6 ⟨4633, 4761, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_194 :
    m5b_32b_evBoxOk 6 ⟨4761, 4889, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_195 :
    m5b_32b_evBoxOk 6 ⟨4889, 5017, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_196 :
    m5b_32b_evBoxOk 6 ⟨5017, 5145, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_197 :
    m5b_32b_evBoxOk 6 ⟨5145, 5273, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_198 :
    m5b_32b_evBoxOk 6 ⟨5273, 5401, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_199 :
    m5b_32b_evBoxOk 6 ⟨5401, 5529, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_200 :
    m5b_32b_evBoxOk 6 ⟨5529, 5657, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_201 :
    m5b_32b_evBoxOk 6 ⟨5657, 5785, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_202 :
    m5b_32b_evBoxOk 6 ⟨5785, 5913, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_203 :
    m5b_32b_evBoxOk 6 ⟨5913, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_32b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_m11 m5b_32b_m12 m5b_32b_m22
      m5b_32b_m11Col m5b_32b_m12Col m5b_32b_m22Col
      m5b_32b_hsI m5b_32b_hσI m5b_32b_heI
      6 48 1
      1233 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_m11 m5b_32b_m12 m5b_32b_m22
      m5b_32b_m11Col m5b_32b_m12Col m5b_32b_m22Col
      m5b_32b_hsI m5b_32b_hσI m5b_32b_heI
      6 48 1
      7 1 (m5b_32b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_59 <|
  hr
private theorem m5b_32b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_m11 m5b_32b_m12 m5b_32b_m22
      m5b_32b_m11Col m5b_32b_m12Col m5b_32b_m22Col
      m5b_32b_hsI m5b_32b_hσI m5b_32b_heI
      6 48 1
      1521 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_m11 m5b_32b_m12 m5b_32b_m22
      m5b_32b_m11Col m5b_32b_m12Col m5b_32b_m22Col
      m5b_32b_hsI m5b_32b_hσI m5b_32b_heI
      6 48 1
      1233 128 (m5b_32b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_119 <|
  hr
private theorem m5b_32b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_m11 m5b_32b_m12 m5b_32b_m22
      m5b_32b_m11Col m5b_32b_m12Col m5b_32b_m22Col
      m5b_32b_hsI m5b_32b_hσI m5b_32b_heI
      6 48 1
      3289 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_m11 m5b_32b_m12 m5b_32b_m22
      m5b_32b_m11Col m5b_32b_m12Col m5b_32b_m22Col
      m5b_32b_hsI m5b_32b_hσI m5b_32b_heI
      6 48 1
      1521 128 (m5b_32b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_179 <|
  hr
private theorem m5b_32b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_m11 m5b_32b_m12 m5b_32b_m22
      m5b_32b_m11Col m5b_32b_m12Col m5b_32b_m22Col
      m5b_32b_hsI m5b_32b_hσI m5b_32b_heI
      6 48 1
      3289 128 m5b_32b_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_32b_ev6_203 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5b_32b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_m11 m5b_32b_m12 m5b_32b_m22
      m5b_32b_m11Col m5b_32b_m12Col m5b_32b_m22Col
      m5b_32b_hsI m5b_32b_hσI m5b_32b_heI
      6 48 1
      7 1 m5b_32b_ev6_boxes = true :=
  m5b_32b_ev6_ok_s0 <|
  m5b_32b_ev6_ok_s1 <|
  m5b_32b_ev6_ok_s2 <|
  m5b_32b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
