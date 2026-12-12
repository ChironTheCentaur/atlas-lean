/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B17bCore

/-!
# Mixed Even Chunk 3 for `[0.509,0.5105]x[1.3275,1.33]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m5b_17b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_17b_ev6_0 :
    m5b_17b_evBoxOk 6 ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_1 :
    m5b_17b_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_2 :
    m5b_17b_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_3 :
    m5b_17b_evBoxOk 6 ⟨901, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_4 :
    m5b_17b_evBoxOk 6 ⟨905, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_5 :
    m5b_17b_evBoxOk 6 ⟨909, 913, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_6 :
    m5b_17b_evBoxOk 6 ⟨913, 917, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_7 :
    m5b_17b_evBoxOk 6 ⟨917, 921, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_8 :
    m5b_17b_evBoxOk 6 ⟨921, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_9 :
    m5b_17b_evBoxOk 6 ⟨929, 937, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_10 :
    m5b_17b_evBoxOk 6 ⟨937, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_11 :
    m5b_17b_evBoxOk 6 ⟨945, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_12 :
    m5b_17b_evBoxOk 6 ⟨953, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_13 :
    m5b_17b_evBoxOk 6 ⟨961, 969, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_14 :
    m5b_17b_evBoxOk 6 ⟨969, 977, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_15 :
    m5b_17b_evBoxOk 6 ⟨977, 985, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_16 :
    m5b_17b_evBoxOk 6 ⟨985, 993, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_17 :
    m5b_17b_evBoxOk 6 ⟨993, 1001, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_18 :
    m5b_17b_evBoxOk 6 ⟨1001, 1009, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_19 :
    m5b_17b_evBoxOk 6 ⟨1009, 1017, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_20 :
    m5b_17b_evBoxOk 6 ⟨1017, 1025, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_21 :
    m5b_17b_evBoxOk 6 ⟨1025, 1033, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_22 :
    m5b_17b_evBoxOk 6 ⟨1033, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_23 :
    m5b_17b_evBoxOk 6 ⟨1041, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_24 :
    m5b_17b_evBoxOk 6 ⟨1049, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_25 :
    m5b_17b_evBoxOk 6 ⟨1057, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_26 :
    m5b_17b_evBoxOk 6 ⟨1065, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_27 :
    m5b_17b_evBoxOk 6 ⟨1073, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_28 :
    m5b_17b_evBoxOk 6 ⟨1081, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_29 :
    m5b_17b_evBoxOk 6 ⟨1089, 1097, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_30 :
    m5b_17b_evBoxOk 6 ⟨1097, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_31 :
    m5b_17b_evBoxOk 6 ⟨1105, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_32 :
    m5b_17b_evBoxOk 6 ⟨1113, 1121, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_33 :
    m5b_17b_evBoxOk 6 ⟨1121, 1129, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_34 :
    m5b_17b_evBoxOk 6 ⟨1129, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_35 :
    m5b_17b_evBoxOk 6 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_36 :
    m5b_17b_evBoxOk 6 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_37 :
    m5b_17b_evBoxOk 6 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_38 :
    m5b_17b_evBoxOk 6 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_39 :
    m5b_17b_evBoxOk 6 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_40 :
    m5b_17b_evBoxOk 6 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_41 :
    m5b_17b_evBoxOk 6 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_42 :
    m5b_17b_evBoxOk 6 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_43 :
    m5b_17b_evBoxOk 6 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_44 :
    m5b_17b_evBoxOk 6 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_45 :
    m5b_17b_evBoxOk 6 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_46 :
    m5b_17b_evBoxOk 6 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_47 :
    m5b_17b_evBoxOk 6 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_48 :
    m5b_17b_evBoxOk 6 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_49 :
    m5b_17b_evBoxOk 6 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_50 :
    m5b_17b_evBoxOk 6 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_51 :
    m5b_17b_evBoxOk 6 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_52 :
    m5b_17b_evBoxOk 6 ⟨1201, 1205, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_53 :
    m5b_17b_evBoxOk 6 ⟨1205, 1209, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_54 :
    m5b_17b_evBoxOk 6 ⟨1209, 1213, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_55 :
    m5b_17b_evBoxOk 6 ⟨1213, 1217, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_56 :
    m5b_17b_evBoxOk 6 ⟨1217, 1221, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_57 :
    m5b_17b_evBoxOk 6 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_58 :
    m5b_17b_evBoxOk 6 ⟨1223, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_59 :
    m5b_17b_evBoxOk 6 ⟨1225, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_60 :
    m5b_17b_evBoxOk 6 ⟨1227, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_61 :
    m5b_17b_evBoxOk 6 ⟨1229, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_62 :
    m5b_17b_evBoxOk 6 ⟨1231, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_63 :
    m5b_17b_evBoxOk 6 ⟨1233, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_64 :
    m5b_17b_evBoxOk 6 ⟨1235, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_65 :
    m5b_17b_evBoxOk 6 ⟨1237, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_66 :
    m5b_17b_evBoxOk 6 ⟨1239, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_67 :
    m5b_17b_evBoxOk 6 ⟨1241, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_68 :
    m5b_17b_evBoxOk 6 ⟨1243, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_69 :
    m5b_17b_evBoxOk 6 ⟨1245, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_70 :
    m5b_17b_evBoxOk 6 ⟨1247, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_71 :
    m5b_17b_evBoxOk 6 ⟨1249, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_72 :
    m5b_17b_evBoxOk 6 ⟨1251, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_73 :
    m5b_17b_evBoxOk 6 ⟨1253, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_74 :
    m5b_17b_evBoxOk 6 ⟨1255, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_75 :
    m5b_17b_evBoxOk 6 ⟨1257, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_76 :
    m5b_17b_evBoxOk 6 ⟨1259, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_77 :
    m5b_17b_evBoxOk 6 ⟨1261, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_78 :
    m5b_17b_evBoxOk 6 ⟨1263, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_79 :
    m5b_17b_evBoxOk 6 ⟨1265, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_80 :
    m5b_17b_evBoxOk 6 ⟨1267, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_81 :
    m5b_17b_evBoxOk 6 ⟨1269, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_82 :
    m5b_17b_evBoxOk 6 ⟨1271, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_83 :
    m5b_17b_evBoxOk 6 ⟨1273, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_84 :
    m5b_17b_evBoxOk 6 ⟨1275, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_85 :
    m5b_17b_evBoxOk 6 ⟨1277, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_86 :
    m5b_17b_evBoxOk 6 ⟨1279, 1281, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_87 :
    m5b_17b_evBoxOk 6 ⟨1281, 1283, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_88 :
    m5b_17b_evBoxOk 6 ⟨1283, 1285, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_89 :
    m5b_17b_evBoxOk 6 ⟨1285, 1287, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_90 :
    m5b_17b_evBoxOk 6 ⟨1287, 1289, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_91 :
    m5b_17b_evBoxOk 6 ⟨1289, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_92 :
    m5b_17b_evBoxOk 6 ⟨1291, 1293, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_93 :
    m5b_17b_evBoxOk 6 ⟨1293, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_94 :
    m5b_17b_evBoxOk 6 ⟨1295, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_95 :
    m5b_17b_evBoxOk 6 ⟨1297, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_96 :
    m5b_17b_evBoxOk 6 ⟨1299, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_97 :
    m5b_17b_evBoxOk 6 ⟨1301, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_98 :
    m5b_17b_evBoxOk 6 ⟨1303, 1305, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_99 :
    m5b_17b_evBoxOk 6 ⟨1305, 1307, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_100 :
    m5b_17b_evBoxOk 6 ⟨1307, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_101 :
    m5b_17b_evBoxOk 6 ⟨1309, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_102 :
    m5b_17b_evBoxOk 6 ⟨1311, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_103 :
    m5b_17b_evBoxOk 6 ⟨1313, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_104 :
    m5b_17b_evBoxOk 6 ⟨1315, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_105 :
    m5b_17b_evBoxOk 6 ⟨1317, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_106 :
    m5b_17b_evBoxOk 6 ⟨1319, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_107 :
    m5b_17b_evBoxOk 6 ⟨1321, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_108 :
    m5b_17b_evBoxOk 6 ⟨1323, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_109 :
    m5b_17b_evBoxOk 6 ⟨1325, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_110 :
    m5b_17b_evBoxOk 6 ⟨1327, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_111 :
    m5b_17b_evBoxOk 6 ⟨1329, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_112 :
    m5b_17b_evBoxOk 6 ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_113 :
    m5b_17b_evBoxOk 6 ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_114 :
    m5b_17b_evBoxOk 6 ⟨1335, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_115 :
    m5b_17b_evBoxOk 6 ⟨1337, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_116 :
    m5b_17b_evBoxOk 6 ⟨1339, 1343, 128, 19, 7, 2⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_117 :
    m5b_17b_evBoxOk 6 ⟨1343, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_118 :
    m5b_17b_evBoxOk 6 ⟨1347, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_119 :
    m5b_17b_evBoxOk 6 ⟨1351, 1355, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_120 :
    m5b_17b_evBoxOk 6 ⟨1355, 1359, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_121 :
    m5b_17b_evBoxOk 6 ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_122 :
    m5b_17b_evBoxOk 6 ⟨1363, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_123 :
    m5b_17b_evBoxOk 6 ⟨1367, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_124 :
    m5b_17b_evBoxOk 6 ⟨1371, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_125 :
    m5b_17b_evBoxOk 6 ⟨1375, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_126 :
    m5b_17b_evBoxOk 6 ⟨1379, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_127 :
    m5b_17b_evBoxOk 6 ⟨1383, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_128 :
    m5b_17b_evBoxOk 6 ⟨1387, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_129 :
    m5b_17b_evBoxOk 6 ⟨1391, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_130 :
    m5b_17b_evBoxOk 6 ⟨1395, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_131 :
    m5b_17b_evBoxOk 6 ⟨1399, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_132 :
    m5b_17b_evBoxOk 6 ⟨1403, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_133 :
    m5b_17b_evBoxOk 6 ⟨1407, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_134 :
    m5b_17b_evBoxOk 6 ⟨1411, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_135 :
    m5b_17b_evBoxOk 6 ⟨1415, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_136 :
    m5b_17b_evBoxOk 6 ⟨1419, 1423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_137 :
    m5b_17b_evBoxOk 6 ⟨1423, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_138 :
    m5b_17b_evBoxOk 6 ⟨1427, 1431, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_139 :
    m5b_17b_evBoxOk 6 ⟨1431, 1435, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_140 :
    m5b_17b_evBoxOk 6 ⟨1435, 1439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_141 :
    m5b_17b_evBoxOk 6 ⟨1439, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_142 :
    m5b_17b_evBoxOk 6 ⟨1443, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_143 :
    m5b_17b_evBoxOk 6 ⟨1447, 1451, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_144 :
    m5b_17b_evBoxOk 6 ⟨1451, 1459, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_145 :
    m5b_17b_evBoxOk 6 ⟨1459, 1467, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_146 :
    m5b_17b_evBoxOk 6 ⟨1467, 1475, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_147 :
    m5b_17b_evBoxOk 6 ⟨1475, 1483, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_148 :
    m5b_17b_evBoxOk 6 ⟨1483, 1491, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_149 :
    m5b_17b_evBoxOk 6 ⟨1491, 1499, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_150 :
    m5b_17b_evBoxOk 6 ⟨1499, 1507, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_151 :
    m5b_17b_evBoxOk 6 ⟨1507, 1515, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_152 :
    m5b_17b_evBoxOk 6 ⟨1515, 1523, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_153 :
    m5b_17b_evBoxOk 6 ⟨1523, 1531, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_154 :
    m5b_17b_evBoxOk 6 ⟨1531, 1539, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_155 :
    m5b_17b_evBoxOk 6 ⟨1539, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_156 :
    m5b_17b_evBoxOk 6 ⟨1547, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_157 :
    m5b_17b_evBoxOk 6 ⟨1555, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_158 :
    m5b_17b_evBoxOk 6 ⟨1563, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_159 :
    m5b_17b_evBoxOk 6 ⟨1571, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_160 :
    m5b_17b_evBoxOk 6 ⟨1579, 1587, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_161 :
    m5b_17b_evBoxOk 6 ⟨1587, 1595, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_162 :
    m5b_17b_evBoxOk 6 ⟨1595, 1603, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_163 :
    m5b_17b_evBoxOk 6 ⟨1603, 1611, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_164 :
    m5b_17b_evBoxOk 6 ⟨1611, 1619, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_165 :
    m5b_17b_evBoxOk 6 ⟨1619, 1627, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_166 :
    m5b_17b_evBoxOk 6 ⟨1627, 1643, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_167 :
    m5b_17b_evBoxOk 6 ⟨1643, 1659, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_168 :
    m5b_17b_evBoxOk 6 ⟨1659, 1675, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_169 :
    m5b_17b_evBoxOk 6 ⟨1675, 1691, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_170 :
    m5b_17b_evBoxOk 6 ⟨1691, 1707, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_171 :
    m5b_17b_evBoxOk 6 ⟨1707, 1723, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_172 :
    m5b_17b_evBoxOk 6 ⟨1723, 1739, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_173 :
    m5b_17b_evBoxOk 6 ⟨1739, 1755, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_174 :
    m5b_17b_evBoxOk 6 ⟨1755, 1771, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_175 :
    m5b_17b_evBoxOk 6 ⟨1771, 1787, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_176 :
    m5b_17b_evBoxOk 6 ⟨1787, 1803, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_177 :
    m5b_17b_evBoxOk 6 ⟨1803, 1819, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_178 :
    m5b_17b_evBoxOk 6 ⟨1819, 1835, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_179 :
    m5b_17b_evBoxOk 6 ⟨1835, 1851, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_180 :
    m5b_17b_evBoxOk 6 ⟨1851, 1867, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_181 :
    m5b_17b_evBoxOk 6 ⟨1867, 1883, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_182 :
    m5b_17b_evBoxOk 6 ⟨1883, 1899, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_183 :
    m5b_17b_evBoxOk 6 ⟨1899, 1915, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_184 :
    m5b_17b_evBoxOk 6 ⟨1915, 1947, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_185 :
    m5b_17b_evBoxOk 6 ⟨1947, 1979, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_186 :
    m5b_17b_evBoxOk 6 ⟨1979, 2011, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_187 :
    m5b_17b_evBoxOk 6 ⟨2011, 2043, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_188 :
    m5b_17b_evBoxOk 6 ⟨2043, 2075, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_189 :
    m5b_17b_evBoxOk 6 ⟨2075, 2107, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_190 :
    m5b_17b_evBoxOk 6 ⟨2107, 2139, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_191 :
    m5b_17b_evBoxOk 6 ⟨2139, 2171, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_192 :
    m5b_17b_evBoxOk 6 ⟨2171, 2203, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_193 :
    m5b_17b_evBoxOk 6 ⟨2203, 2235, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_194 :
    m5b_17b_evBoxOk 6 ⟨2235, 2267, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_195 :
    m5b_17b_evBoxOk 6 ⟨2267, 2299, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_196 :
    m5b_17b_evBoxOk 6 ⟨2299, 2331, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_197 :
    m5b_17b_evBoxOk 6 ⟨2331, 2363, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_198 :
    m5b_17b_evBoxOk 6 ⟨2363, 2395, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_199 :
    m5b_17b_evBoxOk 6 ⟨2395, 2427, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_200 :
    m5b_17b_evBoxOk 6 ⟨2427, 2459, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_201 :
    m5b_17b_evBoxOk 6 ⟨2459, 2523, 128, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_202 :
    m5b_17b_evBoxOk 6 ⟨2523, 2587, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_203 :
    m5b_17b_evBoxOk 6 ⟨2587, 2651, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_204 :
    m5b_17b_evBoxOk 6 ⟨2651, 2715, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_205 :
    m5b_17b_evBoxOk 6 ⟨2715, 2779, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_206 :
    m5b_17b_evBoxOk 6 ⟨2779, 2843, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_207 :
    m5b_17b_evBoxOk 6 ⟨2843, 2907, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_208 :
    m5b_17b_evBoxOk 6 ⟨2907, 2971, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_209 :
    m5b_17b_evBoxOk 6 ⟨2971, 3035, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_210 :
    m5b_17b_evBoxOk 6 ⟨3035, 3099, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_211 :
    m5b_17b_evBoxOk 6 ⟨3099, 3163, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_212 :
    m5b_17b_evBoxOk 6 ⟨3163, 3227, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_213 :
    m5b_17b_evBoxOk 6 ⟨3227, 3291, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_214 :
    m5b_17b_evBoxOk 6 ⟨3291, 3355, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_215 :
    m5b_17b_evBoxOk 6 ⟨3355, 3419, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_216 :
    m5b_17b_evBoxOk 6 ⟨3419, 3483, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_217 :
    m5b_17b_evBoxOk 6 ⟨3483, 3547, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_218 :
    m5b_17b_evBoxOk 6 ⟨3547, 3611, 128, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_219 :
    m5b_17b_evBoxOk 6 ⟨3611, 3739, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_220 :
    m5b_17b_evBoxOk 6 ⟨3739, 3867, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_221 :
    m5b_17b_evBoxOk 6 ⟨3867, 3995, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_222 :
    m5b_17b_evBoxOk 6 ⟨3995, 4123, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_223 :
    m5b_17b_evBoxOk 6 ⟨4123, 4251, 128, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_224 :
    m5b_17b_evBoxOk 6 ⟨4251, 4379, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_225 :
    m5b_17b_evBoxOk 6 ⟨4379, 4507, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_226 :
    m5b_17b_evBoxOk 6 ⟨4507, 4635, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_227 :
    m5b_17b_evBoxOk 6 ⟨4635, 4763, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_228 :
    m5b_17b_evBoxOk 6 ⟨4763, 4891, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_229 :
    m5b_17b_evBoxOk 6 ⟨4891, 5019, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_230 :
    m5b_17b_evBoxOk 6 ⟨5019, 5147, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_231 :
    m5b_17b_evBoxOk 6 ⟨5147, 5275, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_232 :
    m5b_17b_evBoxOk 6 ⟨5275, 5403, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_233 :
    m5b_17b_evBoxOk 6 ⟨5403, 5531, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_234 :
    m5b_17b_evBoxOk 6 ⟨5531, 5659, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_235 :
    m5b_17b_evBoxOk 6 ⟨5659, 5787, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_236 :
    m5b_17b_evBoxOk 6 ⟨5787, 5915, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_237 :
    m5b_17b_evBoxOk 6 ⟨5915, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_17b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_17b_m11 m5b_17b_m12 m5b_17b_m22
      m5b_17b_m11Col m5b_17b_m12Col m5b_17b_m22Col
      m5b_17b_hsI m5b_17b_hσI m5b_17b_heI
      6 48 1
      1227 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_17b_m11 m5b_17b_m12 m5b_17b_m22
      m5b_17b_m11Col m5b_17b_m12Col m5b_17b_m22Col
      m5b_17b_hsI m5b_17b_hσI m5b_17b_heI
      6 48 1
      7 1 (m5b_17b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_59 <|
  hr
private theorem m5b_17b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_17b_m11 m5b_17b_m12 m5b_17b_m22
      m5b_17b_m11Col m5b_17b_m12Col m5b_17b_m22Col
      m5b_17b_hsI m5b_17b_hσI m5b_17b_heI
      6 48 1
      1355 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_17b_m11 m5b_17b_m12 m5b_17b_m22
      m5b_17b_m11Col m5b_17b_m12Col m5b_17b_m22Col
      m5b_17b_hsI m5b_17b_hσI m5b_17b_heI
      6 48 1
      1227 128 (m5b_17b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_119 <|
  hr
private theorem m5b_17b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_17b_m11 m5b_17b_m12 m5b_17b_m22
      m5b_17b_m11Col m5b_17b_m12Col m5b_17b_m22Col
      m5b_17b_hsI m5b_17b_hσI m5b_17b_heI
      6 48 1
      1851 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_17b_m11 m5b_17b_m12 m5b_17b_m22
      m5b_17b_m11Col m5b_17b_m12Col m5b_17b_m22Col
      m5b_17b_hsI m5b_17b_hσI m5b_17b_heI
      6 48 1
      1355 128 (m5b_17b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_179 <|
  hr
private theorem m5b_17b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_17b_m11 m5b_17b_m12 m5b_17b_m22
      m5b_17b_m11Col m5b_17b_m12Col m5b_17b_m22Col
      m5b_17b_hsI m5b_17b_hσI m5b_17b_heI
      6 48 1
      1851 128 m5b_17b_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_17b_ev6_237 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5b_17b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_17b_m11 m5b_17b_m12 m5b_17b_m22
      m5b_17b_m11Col m5b_17b_m12Col m5b_17b_m22Col
      m5b_17b_hsI m5b_17b_hσI m5b_17b_heI
      6 48 1
      7 1 m5b_17b_ev6_boxes = true :=
  m5b_17b_ev6_ok_s0 <|
  m5b_17b_ev6_ok_s1 <|
  m5b_17b_ev6_ok_s2 <|
  m5b_17b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
