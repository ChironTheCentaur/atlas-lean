/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20aCore

/-!
# Mixed Odd Chunk 3 for `[0.516,0.517]x[1.3,1.3025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8b_20a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_20a_od3_0 :
    m8b_20a_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_1 :
    m8b_20a_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_2 :
    m8b_20a_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_3 :
    m8b_20a_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_4 :
    m8b_20a_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_5 :
    m8b_20a_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_6 :
    m8b_20a_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_7 :
    m8b_20a_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_8 :
    m8b_20a_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_9 :
    m8b_20a_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_10 :
    m8b_20a_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_11 :
    m8b_20a_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_12 :
    m8b_20a_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_13 :
    m8b_20a_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_14 :
    m8b_20a_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_15 :
    m8b_20a_odBoxOk 3
      ⟨279, 280, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_16 :
    m8b_20a_odBoxOk 3
      ⟨280, 281, 64, 44, 18, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_17 :
    m8b_20a_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_18 :
    m8b_20a_odBoxOk 3
      ⟨563, 564, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_19 :
    m8b_20a_odBoxOk 3
      ⟨564, 565, 128, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_20 :
    m8b_20a_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_21 :
    m8b_20a_odBoxOk 3
      ⟨566, 567, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_22 :
    m8b_20a_odBoxOk 3
      ⟨567, 568, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_23 :
    m8b_20a_odBoxOk 3
      ⟨1136, 1137, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_24 :
    m8b_20a_odBoxOk 3
      ⟨1137, 1138, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_25 :
    m8b_20a_odBoxOk 3
      ⟨1138, 1139, 256, 50, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_26 :
    m8b_20a_odBoxOk 3
      ⟨1139, 1140, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_27 :
    m8b_20a_odBoxOk 3
      ⟨1140, 1141, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_28 :
    m8b_20a_odBoxOk 3
      ⟨1141, 1142, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_29 :
    m8b_20a_odBoxOk 3
      ⟨1142, 1143, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_30 :
    m8b_20a_odBoxOk 3
      ⟨1143, 1144, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_31 :
    m8b_20a_odBoxOk 3
      ⟨1144, 1145, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_32 :
    m8b_20a_odBoxOk 3
      ⟨1145, 1146, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_33 :
    m8b_20a_odBoxOk 3
      ⟨1146, 1147, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_34 :
    m8b_20a_odBoxOk 3
      ⟨1147, 1148, 256, 50, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_35 :
    m8b_20a_odBoxOk 3
      ⟨1148, 1149, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_36 :
    m8b_20a_odBoxOk 3
      ⟨1149, 1151, 256, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_37 :
    m8b_20a_odBoxOk 3
      ⟨1151, 1153, 256, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_38 :
    m8b_20a_odBoxOk 3
      ⟨2306, 2307, 512, 50, 18, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_39 :
    m8b_20a_odBoxOk 3
      ⟨2307, 2308, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_40 :
    m8b_20a_odBoxOk 3
      ⟨1154, 1155, 256, 50, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_41 :
    m8b_20a_odBoxOk 3
      ⟨1155, 1156, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_42 :
    m8b_20a_odBoxOk 3
      ⟨1156, 1157, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_43 :
    m8b_20a_odBoxOk 3
      ⟨1157, 1158, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_44 :
    m8b_20a_odBoxOk 3
      ⟨1158, 1159, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_45 :
    m8b_20a_odBoxOk 3
      ⟨1159, 1161, 256, 44, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_46 :
    m8b_20a_odBoxOk 3
      ⟨1161, 1163, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_47 :
    m8b_20a_odBoxOk 3
      ⟨1163, 1165, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_48 :
    m8b_20a_odBoxOk 3
      ⟨1165, 1167, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_49 :
    m8b_20a_odBoxOk 3
      ⟨1167, 1169, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_50 :
    m8b_20a_odBoxOk 3
      ⟨1169, 1171, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_51 :
    m8b_20a_odBoxOk 3
      ⟨1171, 1173, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_52 :
    m8b_20a_odBoxOk 3
      ⟨1173, 1175, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_53 :
    m8b_20a_odBoxOk 3
      ⟨1175, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_54 :
    m8b_20a_odBoxOk 3
      ⟨1177, 1179, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_55 :
    m8b_20a_odBoxOk 3
      ⟨1179, 1183, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_56 :
    m8b_20a_odBoxOk 3
      ⟨1183, 1187, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_57 :
    m8b_20a_odBoxOk 3
      ⟨1187, 1191, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_58 :
    m8b_20a_odBoxOk 3
      ⟨1191, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_59 :
    m8b_20a_odBoxOk 3
      ⟨1195, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_60 :
    m8b_20a_odBoxOk 3
      ⟨1199, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_61 :
    m8b_20a_odBoxOk 3
      ⟨1203, 1207, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_62 :
    m8b_20a_odBoxOk 3
      ⟨1207, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_63 :
    m8b_20a_odBoxOk 3
      ⟨1211, 1215, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_64 :
    m8b_20a_odBoxOk 3
      ⟨1215, 1219, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_65 :
    m8b_20a_odBoxOk 3
      ⟨1219, 1223, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_66 :
    m8b_20a_odBoxOk 3
      ⟨1223, 1227, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_67 :
    m8b_20a_odBoxOk 3
      ⟨1227, 1231, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_68 :
    m8b_20a_odBoxOk 3
      ⟨1231, 1235, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_69 :
    m8b_20a_odBoxOk 3
      ⟨1235, 1243, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_70 :
    m8b_20a_odBoxOk 3
      ⟨1243, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_71 :
    m8b_20a_odBoxOk 3
      ⟨1251, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_72 :
    m8b_20a_odBoxOk 3
      ⟨1259, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_73 :
    m8b_20a_odBoxOk 3
      ⟨1267, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_74 :
    m8b_20a_odBoxOk 3
      ⟨1275, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_75 :
    m8b_20a_odBoxOk 3
      ⟨1283, 1291, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_76 :
    m8b_20a_odBoxOk 3
      ⟨1291, 1299, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_77 :
    m8b_20a_odBoxOk 3
      ⟨1299, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_78 :
    m8b_20a_odBoxOk 3
      ⟨1307, 1315, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_79 :
    m8b_20a_odBoxOk 3
      ⟨1315, 1323, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_80 :
    m8b_20a_odBoxOk 3
      ⟨1323, 1331, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_81 :
    m8b_20a_odBoxOk 3
      ⟨1331, 1339, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_82 :
    m8b_20a_odBoxOk 3
      ⟨1339, 1347, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_83 :
    m8b_20a_odBoxOk 3
      ⟨1347, 1355, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_84 :
    m8b_20a_odBoxOk 3
      ⟨1355, 1363, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_85 :
    m8b_20a_odBoxOk 3
      ⟨1363, 1371, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_86 :
    m8b_20a_odBoxOk 3
      ⟨1371, 1379, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_87 :
    m8b_20a_odBoxOk 3
      ⟨1379, 1395, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_88 :
    m8b_20a_odBoxOk 3
      ⟨1395, 1411, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_89 :
    m8b_20a_odBoxOk 3
      ⟨1411, 1427, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_90 :
    m8b_20a_odBoxOk 3
      ⟨1427, 1443, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_91 :
    m8b_20a_odBoxOk 3
      ⟨1443, 1459, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_92 :
    m8b_20a_odBoxOk 3
      ⟨1459, 1475, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_93 :
    m8b_20a_odBoxOk 3
      ⟨1475, 1491, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_94 :
    m8b_20a_odBoxOk 3
      ⟨1491, 1507, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_95 :
    m8b_20a_odBoxOk 3
      ⟨1507, 1523, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_96 :
    m8b_20a_odBoxOk 3
      ⟨1523, 1539, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_97 :
    m8b_20a_odBoxOk 3
      ⟨1539, 1555, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_98 :
    m8b_20a_odBoxOk 3
      ⟨1555, 1571, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_99 :
    m8b_20a_odBoxOk 3
      ⟨1571, 1587, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_100 :
    m8b_20a_odBoxOk 3
      ⟨1587, 1603, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_101 :
    m8b_20a_odBoxOk 3
      ⟨1603, 1619, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_102 :
    m8b_20a_odBoxOk 3
      ⟨1619, 1635, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_103 :
    m8b_20a_odBoxOk 3
      ⟨1635, 1667, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_104 :
    m8b_20a_odBoxOk 3
      ⟨1667, 1699, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_105 :
    m8b_20a_odBoxOk 3
      ⟨1699, 1731, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_106 :
    m8b_20a_odBoxOk 3
      ⟨1731, 1763, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_107 :
    m8b_20a_odBoxOk 3
      ⟨1763, 1795, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_108 :
    m8b_20a_odBoxOk 3
      ⟨1795, 1827, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_109 :
    m8b_20a_odBoxOk 3
      ⟨1827, 1859, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_110 :
    m8b_20a_odBoxOk 3
      ⟨1859, 1891, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_111 :
    m8b_20a_odBoxOk 3
      ⟨1891, 1923, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_112 :
    m8b_20a_odBoxOk 3
      ⟨1923, 1955, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_113 :
    m8b_20a_odBoxOk 3
      ⟨1955, 1987, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_114 :
    m8b_20a_odBoxOk 3
      ⟨1987, 2019, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_115 :
    m8b_20a_odBoxOk 3
      ⟨2019, 2051, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_116 :
    m8b_20a_odBoxOk 3
      ⟨2051, 2083, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_117 :
    m8b_20a_odBoxOk 3
      ⟨2083, 2115, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_118 :
    m8b_20a_odBoxOk 3
      ⟨2115, 2147, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_119 :
    m8b_20a_odBoxOk 3
      ⟨2147, 2179, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_120 :
    m8b_20a_odBoxOk 3
      ⟨2179, 2211, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_121 :
    m8b_20a_odBoxOk 3
      ⟨2211, 2243, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_122 :
    m8b_20a_odBoxOk 3
      ⟨2243, 2275, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_123 :
    m8b_20a_odBoxOk 3
      ⟨2275, 2307, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_124 :
    m8b_20a_odBoxOk 3
      ⟨2307, 2339, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_125 :
    m8b_20a_odBoxOk 3
      ⟨2339, 2403, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_126 :
    m8b_20a_odBoxOk 3
      ⟨2403, 2467, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_127 :
    m8b_20a_odBoxOk 3
      ⟨2467, 2531, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_128 :
    m8b_20a_odBoxOk 3
      ⟨2531, 2595, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_129 :
    m8b_20a_odBoxOk 3
      ⟨2595, 2659, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_130 :
    m8b_20a_odBoxOk 3
      ⟨2659, 2723, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_131 :
    m8b_20a_odBoxOk 3
      ⟨2723, 2787, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_132 :
    m8b_20a_odBoxOk 3
      ⟨2787, 2851, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_133 :
    m8b_20a_odBoxOk 3
      ⟨2851, 2915, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_134 :
    m8b_20a_odBoxOk 3
      ⟨2915, 2979, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_135 :
    m8b_20a_odBoxOk 3
      ⟨2979, 3043, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_136 :
    m8b_20a_odBoxOk 3
      ⟨3043, 3107, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_137 :
    m8b_20a_odBoxOk 3
      ⟨3107, 3171, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_138 :
    m8b_20a_odBoxOk 3
      ⟨3171, 3235, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_139 :
    m8b_20a_odBoxOk 3
      ⟨3235, 3299, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_140 :
    m8b_20a_odBoxOk 3
      ⟨3299, 3363, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_141 :
    m8b_20a_odBoxOk 3
      ⟨3363, 3491, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_142 :
    m8b_20a_odBoxOk 3
      ⟨3491, 3619, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_143 :
    m8b_20a_odBoxOk 3
      ⟨3619, 3747, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_144 :
    m8b_20a_odBoxOk 3
      ⟨3747, 3875, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_145 :
    m8b_20a_odBoxOk 3
      ⟨3875, 4003, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_146 :
    m8b_20a_odBoxOk 3
      ⟨4003, 4131, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_147 :
    m8b_20a_odBoxOk 3
      ⟨4131, 4259, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_148 :
    m8b_20a_odBoxOk 3
      ⟨4259, 4387, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_149 :
    m8b_20a_odBoxOk 3
      ⟨4387, 4515, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_150 :
    m8b_20a_odBoxOk 3
      ⟨4515, 4643, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_151 :
    m8b_20a_odBoxOk 3
      ⟨4643, 4771, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_152 :
    m8b_20a_odBoxOk 3
      ⟨4771, 5027, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_153 :
    m8b_20a_odBoxOk 3
      ⟨5027, 5283, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_154 :
    m8b_20a_odBoxOk 3
      ⟨5283, 5539, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_155 :
    m8b_20a_odBoxOk 3
      ⟨5539, 5795, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_156 :
    m8b_20a_odBoxOk 3
      ⟨5795, 6051, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_157 :
    m8b_20a_odBoxOk 3
      ⟨6051, 6307, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_158 :
    m8b_20a_odBoxOk 3
      ⟨6307, 6563, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_159 :
    m8b_20a_odBoxOk 3
      ⟨6563, 6819, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_160 :
    m8b_20a_odBoxOk 3
      ⟨6819, 7075, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_161 :
    m8b_20a_odBoxOk 3
      ⟨7075, 7331, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_162 :
    m8b_20a_odBoxOk 3
      ⟨7331, 7843, 256, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_163 :
    m8b_20a_odBoxOk 3
      ⟨7843, 8355, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_164 :
    m8b_20a_odBoxOk 3
      ⟨8355, 8867, 256, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_165 :
    m8b_20a_odBoxOk 3
      ⟨8867, 9379, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_166 :
    m8b_20a_odBoxOk 3
      ⟨9379, 9891, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_167 :
    m8b_20a_odBoxOk 3
      ⟨9891, 10403, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_168 :
    m8b_20a_odBoxOk 3
      ⟨10403, 10915, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_169 :
    m8b_20a_odBoxOk 3
      ⟨10915, 11427, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_170 :
    m8b_20a_odBoxOk 3
      ⟨11427, 12288, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_20a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 3
      48 1
      1199 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 3
      48 1
      4 1 (m8b_20a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_59 <|
  hr
private theorem m8b_20a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 3
      48 1
      2179 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 3
      48 1
      1199 256 (m8b_20a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_119 <|
  hr
private theorem m8b_20a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 3
      48 1
      2179 256 m8b_20a_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_20a_od3_170 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_20a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_20a_pPos m8b_20a_pNeg m8b_20a_pPosCol m8b_20a_pNegCol
      1032 1034 2600 2605 2000 3
      48 1
      4 1 m8b_20a_od3_boxes = true :=
  m8b_20a_od3_ok_s0 <|
  m8b_20a_od3_ok_s1 <|
  m8b_20a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
