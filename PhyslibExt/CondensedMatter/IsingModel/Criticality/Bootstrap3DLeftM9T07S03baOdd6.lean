/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03baCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.516875]x[1.39775,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t07s_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03ba_od6_0 :
    m9t07s_03ba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_1 :
    m9t07s_03ba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_2 :
    m9t07s_03ba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_3 :
    m9t07s_03ba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_4 :
    m9t07s_03ba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_5 :
    m9t07s_03ba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_6 :
    m9t07s_03ba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_7 :
    m9t07s_03ba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_8 :
    m9t07s_03ba_odBoxOk 6
      ⟨120, 121, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_9 :
    m9t07s_03ba_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_10 :
    m9t07s_03ba_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_11 :
    m9t07s_03ba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_12 :
    m9t07s_03ba_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_13 :
    m9t07s_03ba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_14 :
    m9t07s_03ba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_15 :
    m9t07s_03ba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_16 :
    m9t07s_03ba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_17 :
    m9t07s_03ba_odBoxOk 6
      ⟨250, 251, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_18 :
    m9t07s_03ba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_19 :
    m9t07s_03ba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_20 :
    m9t07s_03ba_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_21 :
    m9t07s_03ba_odBoxOk 6
      ⟨505, 506, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_22 :
    m9t07s_03ba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_23 :
    m9t07s_03ba_odBoxOk 6
      ⟨1013, 1014, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_24 :
    m9t07s_03ba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_25 :
    m9t07s_03ba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_26 :
    m9t07s_03ba_odBoxOk 6
      ⟨1016, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_27 :
    m9t07s_03ba_odBoxOk 6
      ⟨1017, 1018, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_28 :
    m9t07s_03ba_odBoxOk 6
      ⟨1018, 1019, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_29 :
    m9t07s_03ba_odBoxOk 6
      ⟨1019, 1020, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_30 :
    m9t07s_03ba_odBoxOk 6
      ⟨1020, 1021, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_31 :
    m9t07s_03ba_odBoxOk 6
      ⟨1021, 1023, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_32 :
    m9t07s_03ba_odBoxOk 6
      ⟨1023, 1025, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_33 :
    m9t07s_03ba_odBoxOk 6
      ⟨1025, 1027, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_34 :
    m9t07s_03ba_odBoxOk 6
      ⟨1027, 1029, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_35 :
    m9t07s_03ba_odBoxOk 6
      ⟨1029, 1031, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_36 :
    m9t07s_03ba_odBoxOk 6
      ⟨1031, 1035, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_37 :
    m9t07s_03ba_odBoxOk 6
      ⟨1035, 1039, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_38 :
    m9t07s_03ba_odBoxOk 6
      ⟨1039, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_39 :
    m9t07s_03ba_odBoxOk 6
      ⟨1043, 1047, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_40 :
    m9t07s_03ba_odBoxOk 6
      ⟨1047, 1051, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_41 :
    m9t07s_03ba_odBoxOk 6
      ⟨1051, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_42 :
    m9t07s_03ba_odBoxOk 6
      ⟨1055, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_43 :
    m9t07s_03ba_odBoxOk 6
      ⟨1059, 1067, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_44 :
    m9t07s_03ba_odBoxOk 6
      ⟨1067, 1075, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_45 :
    m9t07s_03ba_odBoxOk 6
      ⟨1075, 1083, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_46 :
    m9t07s_03ba_odBoxOk 6
      ⟨1083, 1091, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_47 :
    m9t07s_03ba_odBoxOk 6
      ⟨1091, 1099, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_48 :
    m9t07s_03ba_odBoxOk 6
      ⟨1099, 1107, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_49 :
    m9t07s_03ba_odBoxOk 6
      ⟨1107, 1115, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_50 :
    m9t07s_03ba_odBoxOk 6
      ⟨1115, 1123, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_51 :
    m9t07s_03ba_odBoxOk 6
      ⟨1123, 1131, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_52 :
    m9t07s_03ba_odBoxOk 6
      ⟨1131, 1139, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_53 :
    m9t07s_03ba_odBoxOk 6
      ⟨1139, 1147, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_54 :
    m9t07s_03ba_odBoxOk 6
      ⟨1147, 1155, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_55 :
    m9t07s_03ba_odBoxOk 6
      ⟨1155, 1163, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_56 :
    m9t07s_03ba_odBoxOk 6
      ⟨1163, 1171, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_57 :
    m9t07s_03ba_odBoxOk 6
      ⟨1171, 1179, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_58 :
    m9t07s_03ba_odBoxOk 6
      ⟨1179, 1187, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_59 :
    m9t07s_03ba_odBoxOk 6
      ⟨1187, 1203, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_60 :
    m9t07s_03ba_odBoxOk 6
      ⟨1203, 1219, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_61 :
    m9t07s_03ba_odBoxOk 6
      ⟨1219, 1235, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_62 :
    m9t07s_03ba_odBoxOk 6
      ⟨1235, 1251, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_63 :
    m9t07s_03ba_odBoxOk 6
      ⟨1251, 1267, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_64 :
    m9t07s_03ba_odBoxOk 6
      ⟨1267, 1283, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_65 :
    m9t07s_03ba_odBoxOk 6
      ⟨1283, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_66 :
    m9t07s_03ba_odBoxOk 6
      ⟨1299, 1307, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_67 :
    m9t07s_03ba_odBoxOk 6
      ⟨1307, 1315, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_68 :
    m9t07s_03ba_odBoxOk 6
      ⟨1315, 1323, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_69 :
    m9t07s_03ba_odBoxOk 6
      ⟨1323, 1331, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_70 :
    m9t07s_03ba_odBoxOk 6
      ⟨1331, 1339, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_71 :
    m9t07s_03ba_odBoxOk 6
      ⟨1339, 1347, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_72 :
    m9t07s_03ba_odBoxOk 6
      ⟨1347, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_73 :
    m9t07s_03ba_odBoxOk 6
      ⟨1355, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_74 :
    m9t07s_03ba_odBoxOk 6
      ⟨1363, 1371, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_75 :
    m9t07s_03ba_odBoxOk 6
      ⟨1371, 1379, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_76 :
    m9t07s_03ba_odBoxOk 6
      ⟨1379, 1387, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_77 :
    m9t07s_03ba_odBoxOk 6
      ⟨1387, 1395, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_78 :
    m9t07s_03ba_odBoxOk 6
      ⟨1395, 1403, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_79 :
    m9t07s_03ba_odBoxOk 6
      ⟨1403, 1411, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_80 :
    m9t07s_03ba_odBoxOk 6
      ⟨1411, 1419, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_81 :
    m9t07s_03ba_odBoxOk 6
      ⟨1419, 1427, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_82 :
    m9t07s_03ba_odBoxOk 6
      ⟨1427, 1435, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_83 :
    m9t07s_03ba_odBoxOk 6
      ⟨1435, 1439, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_84 :
    m9t07s_03ba_odBoxOk 6
      ⟨1439, 1443, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_85 :
    m9t07s_03ba_odBoxOk 6
      ⟨1443, 1447, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_86 :
    m9t07s_03ba_odBoxOk 6
      ⟨1447, 1451, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_87 :
    m9t07s_03ba_odBoxOk 6
      ⟨1451, 1455, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_88 :
    m9t07s_03ba_odBoxOk 6
      ⟨1455, 1459, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_89 :
    m9t07s_03ba_odBoxOk 6
      ⟨1459, 1463, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_90 :
    m9t07s_03ba_odBoxOk 6
      ⟨1463, 1467, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_91 :
    m9t07s_03ba_odBoxOk 6
      ⟨1467, 1471, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_92 :
    m9t07s_03ba_odBoxOk 6
      ⟨1471, 1475, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_93 :
    m9t07s_03ba_odBoxOk 6
      ⟨1475, 1479, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_94 :
    m9t07s_03ba_odBoxOk 6
      ⟨1479, 1483, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_95 :
    m9t07s_03ba_odBoxOk 6
      ⟨1483, 1487, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_96 :
    m9t07s_03ba_odBoxOk 6
      ⟨1487, 1491, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_97 :
    m9t07s_03ba_odBoxOk 6
      ⟨1491, 1495, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_98 :
    m9t07s_03ba_odBoxOk 6
      ⟨1495, 1499, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_99 :
    m9t07s_03ba_odBoxOk 6
      ⟨1499, 1503, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_100 :
    m9t07s_03ba_odBoxOk 6
      ⟨1503, 1507, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_101 :
    m9t07s_03ba_odBoxOk 6
      ⟨1507, 1511, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_102 :
    m9t07s_03ba_odBoxOk 6
      ⟨1511, 1515, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_103 :
    m9t07s_03ba_odBoxOk 6
      ⟨1515, 1519, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_104 :
    m9t07s_03ba_odBoxOk 6
      ⟨1519, 1527, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_105 :
    m9t07s_03ba_odBoxOk 6
      ⟨1527, 1535, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_106 :
    m9t07s_03ba_odBoxOk 6
      ⟨1535, 1543, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_107 :
    m9t07s_03ba_odBoxOk 6
      ⟨1543, 1551, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_108 :
    m9t07s_03ba_odBoxOk 6
      ⟨1551, 1559, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_109 :
    m9t07s_03ba_odBoxOk 6
      ⟨1559, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_110 :
    m9t07s_03ba_odBoxOk 6
      ⟨1567, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_111 :
    m9t07s_03ba_odBoxOk 6
      ⟨1575, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_112 :
    m9t07s_03ba_odBoxOk 6
      ⟨1583, 1591, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_113 :
    m9t07s_03ba_odBoxOk 6
      ⟨1591, 1599, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_114 :
    m9t07s_03ba_odBoxOk 6
      ⟨1599, 1615, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_115 :
    m9t07s_03ba_odBoxOk 6
      ⟨1615, 1631, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_116 :
    m9t07s_03ba_odBoxOk 6
      ⟨1631, 1647, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_117 :
    m9t07s_03ba_odBoxOk 6
      ⟨1647, 1663, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_118 :
    m9t07s_03ba_odBoxOk 6
      ⟨1663, 1679, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_119 :
    m9t07s_03ba_odBoxOk 6
      ⟨1679, 1695, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_120 :
    m9t07s_03ba_odBoxOk 6
      ⟨1695, 1711, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_121 :
    m9t07s_03ba_odBoxOk 6
      ⟨1711, 1727, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_122 :
    m9t07s_03ba_odBoxOk 6
      ⟨1727, 1743, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_123 :
    m9t07s_03ba_odBoxOk 6
      ⟨1743, 1759, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_124 :
    m9t07s_03ba_odBoxOk 6
      ⟨1759, 1775, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_125 :
    m9t07s_03ba_odBoxOk 6
      ⟨1775, 1807, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_126 :
    m9t07s_03ba_odBoxOk 6
      ⟨1807, 1839, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_127 :
    m9t07s_03ba_odBoxOk 6
      ⟨1839, 1871, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_128 :
    m9t07s_03ba_odBoxOk 6
      ⟨1871, 1903, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_129 :
    m9t07s_03ba_odBoxOk 6
      ⟨1903, 1935, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_130 :
    m9t07s_03ba_odBoxOk 6
      ⟨1935, 1967, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_131 :
    m9t07s_03ba_odBoxOk 6
      ⟨1967, 1999, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_132 :
    m9t07s_03ba_odBoxOk 6
      ⟨1999, 2031, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_133 :
    m9t07s_03ba_odBoxOk 6
      ⟨2031, 2063, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_134 :
    m9t07s_03ba_odBoxOk 6
      ⟨2063, 2095, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_135 :
    m9t07s_03ba_odBoxOk 6
      ⟨2095, 2127, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_136 :
    m9t07s_03ba_odBoxOk 6
      ⟨2127, 2159, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_137 :
    m9t07s_03ba_odBoxOk 6
      ⟨2159, 2223, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_138 :
    m9t07s_03ba_odBoxOk 6
      ⟨2223, 2287, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_139 :
    m9t07s_03ba_odBoxOk 6
      ⟨2287, 2351, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_140 :
    m9t07s_03ba_odBoxOk 6
      ⟨2351, 2415, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_141 :
    m9t07s_03ba_odBoxOk 6
      ⟨2415, 2479, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_142 :
    m9t07s_03ba_odBoxOk 6
      ⟨2479, 2543, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_143 :
    m9t07s_03ba_odBoxOk 6
      ⟨2543, 2607, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_144 :
    m9t07s_03ba_odBoxOk 6
      ⟨2607, 2671, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_145 :
    m9t07s_03ba_odBoxOk 6
      ⟨2671, 2735, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_146 :
    m9t07s_03ba_odBoxOk 6
      ⟨2735, 2799, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_147 :
    m9t07s_03ba_odBoxOk 6
      ⟨2799, 2863, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_148 :
    m9t07s_03ba_odBoxOk 6
      ⟨2863, 2927, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_149 :
    m9t07s_03ba_odBoxOk 6
      ⟨2927, 2991, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_150 :
    m9t07s_03ba_odBoxOk 6
      ⟨2991, 3055, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_151 :
    m9t07s_03ba_odBoxOk 6
      ⟨3055, 3183, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_152 :
    m9t07s_03ba_odBoxOk 6
      ⟨3183, 3311, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_153 :
    m9t07s_03ba_odBoxOk 6
      ⟨3311, 3439, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_154 :
    m9t07s_03ba_odBoxOk 6
      ⟨3439, 3567, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_155 :
    m9t07s_03ba_odBoxOk 6
      ⟨3567, 3695, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_156 :
    m9t07s_03ba_odBoxOk 6
      ⟨3695, 3823, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_157 :
    m9t07s_03ba_odBoxOk 6
      ⟨3823, 3951, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_158 :
    m9t07s_03ba_odBoxOk 6
      ⟨3951, 4079, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_159 :
    m9t07s_03ba_odBoxOk 6
      ⟨4079, 4207, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_160 :
    m9t07s_03ba_odBoxOk 6
      ⟨4207, 4335, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_161 :
    m9t07s_03ba_odBoxOk 6
      ⟨4335, 4463, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_162 :
    m9t07s_03ba_odBoxOk 6
      ⟨4463, 4591, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_163 :
    m9t07s_03ba_odBoxOk 6
      ⟨4591, 4719, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_164 :
    m9t07s_03ba_odBoxOk 6
      ⟨4719, 4847, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_165 :
    m9t07s_03ba_odBoxOk 6
      ⟨4847, 4975, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_166 :
    m9t07s_03ba_odBoxOk 6
      ⟨4975, 5231, 128, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_167 :
    m9t07s_03ba_odBoxOk 6
      ⟨5231, 5487, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_168 :
    m9t07s_03ba_odBoxOk 6
      ⟨5487, 5743, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_169 :
    m9t07s_03ba_odBoxOk 6
      ⟨11486, 11887, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_170 :
    m9t07s_03ba_odBoxOk 6
      ⟨11887, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_pPos m9t07s_03ba_pNeg m9t07s_03ba_pPosCol m9t07s_03ba_pNegCol
      4134 4135 11182 11184 8000 6
      48 1
      1203 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_pPos m9t07s_03ba_pNeg m9t07s_03ba_pPosCol m9t07s_03ba_pNegCol
      4134 4135 11182 11184 8000 6
      48 1
      7 1 (m9t07s_03ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_59 <|
  hr
private theorem m9t07s_03ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_pPos m9t07s_03ba_pNeg m9t07s_03ba_pPosCol m9t07s_03ba_pNegCol
      4134 4135 11182 11184 8000 6
      48 1
      1695 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_pPos m9t07s_03ba_pNeg m9t07s_03ba_pPosCol m9t07s_03ba_pNegCol
      4134 4135 11182 11184 8000 6
      48 1
      1203 128 (m9t07s_03ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_119 <|
  hr
private theorem m9t07s_03ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_pPos m9t07s_03ba_pNeg m9t07s_03ba_pPosCol m9t07s_03ba_pNegCol
      4134 4135 11182 11184 8000 6
      48 1
      1695 128 m9t07s_03ba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od6_170 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_pPos m9t07s_03ba_pNeg m9t07s_03ba_pPosCol m9t07s_03ba_pNegCol
      4134 4135 11182 11184 8000 6
      48 1
      7 1 m9t07s_03ba_od6_boxes = true :=
  m9t07s_03ba_od6_ok_s0 <|
  m9t07s_03ba_od6_ok_s1 <|
  m9t07s_03ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
