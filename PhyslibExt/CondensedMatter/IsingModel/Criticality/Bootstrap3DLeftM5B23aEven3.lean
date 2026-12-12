/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B23aCore

/-!
# Mixed Even Chunk 3 for `[0.5105,0.512]x[1.265,1.2675]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m5b_23a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_23a_ev6_0 :
    m5b_23a_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_1 :
    m5b_23a_evBoxOk 6 ⟨897, 899, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_2 :
    m5b_23a_evBoxOk 6 ⟨899, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_3 :
    m5b_23a_evBoxOk 6 ⟨903, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_4 :
    m5b_23a_evBoxOk 6 ⟨907, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_5 :
    m5b_23a_evBoxOk 6 ⟨911, 915, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_6 :
    m5b_23a_evBoxOk 6 ⟨915, 923, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_7 :
    m5b_23a_evBoxOk 6 ⟨923, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_8 :
    m5b_23a_evBoxOk 6 ⟨931, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_9 :
    m5b_23a_evBoxOk 6 ⟨939, 947, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_10 :
    m5b_23a_evBoxOk 6 ⟨947, 955, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_11 :
    m5b_23a_evBoxOk 6 ⟨955, 963, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_12 :
    m5b_23a_evBoxOk 6 ⟨963, 971, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_13 :
    m5b_23a_evBoxOk 6 ⟨971, 979, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_14 :
    m5b_23a_evBoxOk 6 ⟨979, 987, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_15 :
    m5b_23a_evBoxOk 6 ⟨987, 995, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_16 :
    m5b_23a_evBoxOk 6 ⟨995, 1003, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_17 :
    m5b_23a_evBoxOk 6 ⟨1003, 1011, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_18 :
    m5b_23a_evBoxOk 6 ⟨1011, 1019, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_19 :
    m5b_23a_evBoxOk 6 ⟨1019, 1027, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_20 :
    m5b_23a_evBoxOk 6 ⟨1027, 1035, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_21 :
    m5b_23a_evBoxOk 6 ⟨1035, 1043, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_22 :
    m5b_23a_evBoxOk 6 ⟨1043, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_23 :
    m5b_23a_evBoxOk 6 ⟨1051, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_24 :
    m5b_23a_evBoxOk 6 ⟨1059, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_25 :
    m5b_23a_evBoxOk 6 ⟨1067, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_26 :
    m5b_23a_evBoxOk 6 ⟨1075, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_27 :
    m5b_23a_evBoxOk 6 ⟨1083, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_28 :
    m5b_23a_evBoxOk 6 ⟨1091, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_29 :
    m5b_23a_evBoxOk 6 ⟨1099, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_30 :
    m5b_23a_evBoxOk 6 ⟨1107, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_31 :
    m5b_23a_evBoxOk 6 ⟨1115, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_32 :
    m5b_23a_evBoxOk 6 ⟨1123, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_33 :
    m5b_23a_evBoxOk 6 ⟨1131, 1139, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_34 :
    m5b_23a_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_35 :
    m5b_23a_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_36 :
    m5b_23a_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_37 :
    m5b_23a_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_38 :
    m5b_23a_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_39 :
    m5b_23a_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_40 :
    m5b_23a_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_41 :
    m5b_23a_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_42 :
    m5b_23a_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_43 :
    m5b_23a_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_44 :
    m5b_23a_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_45 :
    m5b_23a_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_46 :
    m5b_23a_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_47 :
    m5b_23a_evBoxOk 6 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_48 :
    m5b_23a_evBoxOk 6 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_49 :
    m5b_23a_evBoxOk 6 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_50 :
    m5b_23a_evBoxOk 6 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_51 :
    m5b_23a_evBoxOk 6 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_52 :
    m5b_23a_evBoxOk 6 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_53 :
    m5b_23a_evBoxOk 6 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_54 :
    m5b_23a_evBoxOk 6 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_55 :
    m5b_23a_evBoxOk 6 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_56 :
    m5b_23a_evBoxOk 6 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_57 :
    m5b_23a_evBoxOk 6 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_58 :
    m5b_23a_evBoxOk 6 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_59 :
    m5b_23a_evBoxOk 6 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_60 :
    m5b_23a_evBoxOk 6 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_61 :
    m5b_23a_evBoxOk 6 ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_62 :
    m5b_23a_evBoxOk 6 ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_63 :
    m5b_23a_evBoxOk 6 ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_64 :
    m5b_23a_evBoxOk 6 ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_65 :
    m5b_23a_evBoxOk 6 ⟨1263, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_66 :
    m5b_23a_evBoxOk 6 ⟨1267, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_67 :
    m5b_23a_evBoxOk 6 ⟨1271, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_68 :
    m5b_23a_evBoxOk 6 ⟨1275, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_69 :
    m5b_23a_evBoxOk 6 ⟨1279, 1283, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_70 :
    m5b_23a_evBoxOk 6 ⟨1283, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_71 :
    m5b_23a_evBoxOk 6 ⟨1287, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_72 :
    m5b_23a_evBoxOk 6 ⟨1291, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_73 :
    m5b_23a_evBoxOk 6 ⟨1295, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_74 :
    m5b_23a_evBoxOk 6 ⟨1299, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_75 :
    m5b_23a_evBoxOk 6 ⟨1303, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_76 :
    m5b_23a_evBoxOk 6 ⟨1307, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_77 :
    m5b_23a_evBoxOk 6 ⟨1311, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_78 :
    m5b_23a_evBoxOk 6 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_79 :
    m5b_23a_evBoxOk 6 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_80 :
    m5b_23a_evBoxOk 6 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_81 :
    m5b_23a_evBoxOk 6 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_82 :
    m5b_23a_evBoxOk 6 ⟨1331, 1335, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_83 :
    m5b_23a_evBoxOk 6 ⟨1335, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_84 :
    m5b_23a_evBoxOk 6 ⟨1343, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_85 :
    m5b_23a_evBoxOk 6 ⟨1351, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_86 :
    m5b_23a_evBoxOk 6 ⟨1359, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_87 :
    m5b_23a_evBoxOk 6 ⟨1367, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_88 :
    m5b_23a_evBoxOk 6 ⟨1375, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_89 :
    m5b_23a_evBoxOk 6 ⟨1383, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_90 :
    m5b_23a_evBoxOk 6 ⟨1391, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_91 :
    m5b_23a_evBoxOk 6 ⟨1399, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_92 :
    m5b_23a_evBoxOk 6 ⟨1407, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_93 :
    m5b_23a_evBoxOk 6 ⟨1415, 1423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_94 :
    m5b_23a_evBoxOk 6 ⟨1423, 1431, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_95 :
    m5b_23a_evBoxOk 6 ⟨1431, 1439, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_96 :
    m5b_23a_evBoxOk 6 ⟨1439, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_97 :
    m5b_23a_evBoxOk 6 ⟨1447, 1455, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_98 :
    m5b_23a_evBoxOk 6 ⟨1455, 1463, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_99 :
    m5b_23a_evBoxOk 6 ⟨1463, 1471, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_100 :
    m5b_23a_evBoxOk 6 ⟨1471, 1479, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_101 :
    m5b_23a_evBoxOk 6 ⟨1479, 1487, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_102 :
    m5b_23a_evBoxOk 6 ⟨1487, 1495, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_103 :
    m5b_23a_evBoxOk 6 ⟨1495, 1503, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_104 :
    m5b_23a_evBoxOk 6 ⟨1503, 1511, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_105 :
    m5b_23a_evBoxOk 6 ⟨1511, 1519, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_106 :
    m5b_23a_evBoxOk 6 ⟨1519, 1527, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_107 :
    m5b_23a_evBoxOk 6 ⟨1527, 1535, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_108 :
    m5b_23a_evBoxOk 6 ⟨1535, 1543, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_109 :
    m5b_23a_evBoxOk 6 ⟨1543, 1551, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_110 :
    m5b_23a_evBoxOk 6 ⟨1551, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_111 :
    m5b_23a_evBoxOk 6 ⟨1559, 1575, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_112 :
    m5b_23a_evBoxOk 6 ⟨1575, 1591, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_113 :
    m5b_23a_evBoxOk 6 ⟨1591, 1607, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_114 :
    m5b_23a_evBoxOk 6 ⟨1607, 1623, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_115 :
    m5b_23a_evBoxOk 6 ⟨1623, 1639, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_116 :
    m5b_23a_evBoxOk 6 ⟨1639, 1655, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_117 :
    m5b_23a_evBoxOk 6 ⟨1655, 1671, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_118 :
    m5b_23a_evBoxOk 6 ⟨1671, 1687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_119 :
    m5b_23a_evBoxOk 6 ⟨1687, 1703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_120 :
    m5b_23a_evBoxOk 6 ⟨1703, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_121 :
    m5b_23a_evBoxOk 6 ⟨1719, 1735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_122 :
    m5b_23a_evBoxOk 6 ⟨1735, 1751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_123 :
    m5b_23a_evBoxOk 6 ⟨1751, 1767, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_124 :
    m5b_23a_evBoxOk 6 ⟨1767, 1783, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_125 :
    m5b_23a_evBoxOk 6 ⟨1783, 1799, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_126 :
    m5b_23a_evBoxOk 6 ⟨1799, 1815, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_127 :
    m5b_23a_evBoxOk 6 ⟨1815, 1831, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_128 :
    m5b_23a_evBoxOk 6 ⟨1831, 1847, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_129 :
    m5b_23a_evBoxOk 6 ⟨1847, 1863, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_130 :
    m5b_23a_evBoxOk 6 ⟨1863, 1879, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_131 :
    m5b_23a_evBoxOk 6 ⟨1879, 1911, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_132 :
    m5b_23a_evBoxOk 6 ⟨1911, 1943, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_133 :
    m5b_23a_evBoxOk 6 ⟨1943, 1975, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_134 :
    m5b_23a_evBoxOk 6 ⟨1975, 2007, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_135 :
    m5b_23a_evBoxOk 6 ⟨2007, 2039, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_136 :
    m5b_23a_evBoxOk 6 ⟨2039, 2071, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_137 :
    m5b_23a_evBoxOk 6 ⟨2071, 2103, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_138 :
    m5b_23a_evBoxOk 6 ⟨2103, 2135, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_139 :
    m5b_23a_evBoxOk 6 ⟨2135, 2167, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_140 :
    m5b_23a_evBoxOk 6 ⟨2167, 2199, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_141 :
    m5b_23a_evBoxOk 6 ⟨2199, 2231, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_142 :
    m5b_23a_evBoxOk 6 ⟨2231, 2263, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_143 :
    m5b_23a_evBoxOk 6 ⟨2263, 2295, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_144 :
    m5b_23a_evBoxOk 6 ⟨2295, 2327, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_145 :
    m5b_23a_evBoxOk 6 ⟨2327, 2359, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_146 :
    m5b_23a_evBoxOk 6 ⟨2359, 2391, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_147 :
    m5b_23a_evBoxOk 6 ⟨2391, 2423, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_148 :
    m5b_23a_evBoxOk 6 ⟨2423, 2487, 128, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_149 :
    m5b_23a_evBoxOk 6 ⟨2487, 2551, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_150 :
    m5b_23a_evBoxOk 6 ⟨2551, 2615, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_151 :
    m5b_23a_evBoxOk 6 ⟨2615, 2679, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_152 :
    m5b_23a_evBoxOk 6 ⟨2679, 2743, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_153 :
    m5b_23a_evBoxOk 6 ⟨2743, 2807, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_154 :
    m5b_23a_evBoxOk 6 ⟨2807, 2871, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_155 :
    m5b_23a_evBoxOk 6 ⟨2871, 2935, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_156 :
    m5b_23a_evBoxOk 6 ⟨2935, 2999, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_157 :
    m5b_23a_evBoxOk 6 ⟨2999, 3063, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_158 :
    m5b_23a_evBoxOk 6 ⟨3063, 3127, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_159 :
    m5b_23a_evBoxOk 6 ⟨3127, 3191, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_160 :
    m5b_23a_evBoxOk 6 ⟨3191, 3255, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_161 :
    m5b_23a_evBoxOk 6 ⟨3255, 3319, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_162 :
    m5b_23a_evBoxOk 6 ⟨3319, 3383, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_163 :
    m5b_23a_evBoxOk 6 ⟨3383, 3447, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_164 :
    m5b_23a_evBoxOk 6 ⟨3447, 3511, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_165 :
    m5b_23a_evBoxOk 6 ⟨3511, 3575, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_166 :
    m5b_23a_evBoxOk 6 ⟨3575, 3703, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_167 :
    m5b_23a_evBoxOk 6 ⟨3703, 3831, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_168 :
    m5b_23a_evBoxOk 6 ⟨3831, 3959, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_169 :
    m5b_23a_evBoxOk 6 ⟨3959, 4087, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_170 :
    m5b_23a_evBoxOk 6 ⟨4087, 4215, 128, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_171 :
    m5b_23a_evBoxOk 6 ⟨4215, 4343, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_172 :
    m5b_23a_evBoxOk 6 ⟨4343, 4471, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_173 :
    m5b_23a_evBoxOk 6 ⟨4471, 4599, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_174 :
    m5b_23a_evBoxOk 6 ⟨4599, 4727, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_175 :
    m5b_23a_evBoxOk 6 ⟨4727, 4855, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_176 :
    m5b_23a_evBoxOk 6 ⟨4855, 4983, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_177 :
    m5b_23a_evBoxOk 6 ⟨4983, 5111, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_178 :
    m5b_23a_evBoxOk 6 ⟨5111, 5239, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_179 :
    m5b_23a_evBoxOk 6 ⟨5239, 5367, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_180 :
    m5b_23a_evBoxOk 6 ⟨5367, 5495, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_181 :
    m5b_23a_evBoxOk 6 ⟨5495, 5623, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_182 :
    m5b_23a_evBoxOk 6 ⟨5623, 5751, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_183 :
    m5b_23a_evBoxOk 6 ⟨5751, 5879, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_184 :
    m5b_23a_evBoxOk 6 ⟨5879, 6007, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_185 :
    m5b_23a_evBoxOk 6 ⟨6007, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_23a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_m11 m5b_23a_m12 m5b_23a_m22
      m5b_23a_m11Col m5b_23a_m12Col m5b_23a_m22Col
      m5b_23a_hsI m5b_23a_hσI m5b_23a_heI
      6 48 1
      1243 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_m11 m5b_23a_m12 m5b_23a_m22
      m5b_23a_m11Col m5b_23a_m12Col m5b_23a_m22Col
      m5b_23a_hsI m5b_23a_hσI m5b_23a_heI
      6 48 1
      7 1 (m5b_23a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_59 <|
  hr
private theorem m5b_23a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_m11 m5b_23a_m12 m5b_23a_m22
      m5b_23a_m11Col m5b_23a_m12Col m5b_23a_m22Col
      m5b_23a_hsI m5b_23a_hσI m5b_23a_heI
      6 48 1
      1703 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_m11 m5b_23a_m12 m5b_23a_m22
      m5b_23a_m11Col m5b_23a_m12Col m5b_23a_m22Col
      m5b_23a_hsI m5b_23a_hσI m5b_23a_heI
      6 48 1
      1243 128 (m5b_23a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_119 <|
  hr
private theorem m5b_23a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_m11 m5b_23a_m12 m5b_23a_m22
      m5b_23a_m11Col m5b_23a_m12Col m5b_23a_m22Col
      m5b_23a_hsI m5b_23a_hσI m5b_23a_heI
      6 48 1
      5367 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_m11 m5b_23a_m12 m5b_23a_m22
      m5b_23a_m11Col m5b_23a_m12Col m5b_23a_m22Col
      m5b_23a_hsI m5b_23a_hσI m5b_23a_heI
      6 48 1
      1703 128 (m5b_23a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_179 <|
  hr
private theorem m5b_23a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_m11 m5b_23a_m12 m5b_23a_m22
      m5b_23a_m11Col m5b_23a_m12Col m5b_23a_m22Col
      m5b_23a_hsI m5b_23a_hσI m5b_23a_heI
      6 48 1
      5367 128 m5b_23a_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_23a_ev6_185 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5b_23a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_m11 m5b_23a_m12 m5b_23a_m22
      m5b_23a_m11Col m5b_23a_m12Col m5b_23a_m22Col
      m5b_23a_hsI m5b_23a_hσI m5b_23a_heI
      6 48 1
      7 1 m5b_23a_ev6_boxes = true :=
  m5b_23a_ev6_ok_s0 <|
  m5b_23a_ev6_ok_s1 <|
  m5b_23a_ev6_ok_s2 <|
  m5b_23a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
