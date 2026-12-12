/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804baCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.51675]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t08_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04ba_od6_0 :
    m9t08_04ba_odBoxOk 6
      ⟨112, 113, 16, 53, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_1 :
    m9t08_04ba_odBoxOk 6
      ⟨113, 114, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_2 :
    m9t08_04ba_odBoxOk 6
      ⟨114, 115, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_3 :
    m9t08_04ba_odBoxOk 6
      ⟨115, 116, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_4 :
    m9t08_04ba_odBoxOk 6
      ⟨116, 117, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_5 :
    m9t08_04ba_odBoxOk 6
      ⟨117, 118, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_6 :
    m9t08_04ba_odBoxOk 6
      ⟨118, 119, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_7 :
    m9t08_04ba_odBoxOk 6
      ⟨119, 120, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_8 :
    m9t08_04ba_odBoxOk 6
      ⟨240, 241, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_9 :
    m9t08_04ba_odBoxOk 6
      ⟨241, 242, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_10 :
    m9t08_04ba_odBoxOk 6
      ⟨242, 243, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_11 :
    m9t08_04ba_odBoxOk 6
      ⟨243, 244, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_12 :
    m9t08_04ba_odBoxOk 6
      ⟨244, 245, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_13 :
    m9t08_04ba_odBoxOk 6
      ⟨245, 246, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_14 :
    m9t08_04ba_odBoxOk 6
      ⟨246, 247, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_15 :
    m9t08_04ba_odBoxOk 6
      ⟨247, 248, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_16 :
    m9t08_04ba_odBoxOk 6
      ⟨248, 249, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_17 :
    m9t08_04ba_odBoxOk 6
      ⟨249, 250, 32, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_18 :
    m9t08_04ba_odBoxOk 6
      ⟨250, 251, 32, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_19 :
    m9t08_04ba_odBoxOk 6
      ⟨502, 503, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_20 :
    m9t08_04ba_odBoxOk 6
      ⟨503, 504, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_21 :
    m9t08_04ba_odBoxOk 6
      ⟨504, 505, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_22 :
    m9t08_04ba_odBoxOk 6
      ⟨505, 506, 64, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_23 :
    m9t08_04ba_odBoxOk 6
      ⟨506, 507, 64, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_24 :
    m9t08_04ba_odBoxOk 6
      ⟨1014, 1015, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_25 :
    m9t08_04ba_odBoxOk 6
      ⟨1015, 1016, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_26 :
    m9t08_04ba_odBoxOk 6
      ⟨1016, 1017, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_27 :
    m9t08_04ba_odBoxOk 6
      ⟨1017, 1018, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_28 :
    m9t08_04ba_odBoxOk 6
      ⟨1018, 1019, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_29 :
    m9t08_04ba_odBoxOk 6
      ⟨1019, 1020, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_30 :
    m9t08_04ba_odBoxOk 6
      ⟨1020, 1021, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_31 :
    m9t08_04ba_odBoxOk 6
      ⟨1021, 1022, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_32 :
    m9t08_04ba_odBoxOk 6
      ⟨1022, 1023, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_33 :
    m9t08_04ba_odBoxOk 6
      ⟨1023, 1024, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_34 :
    m9t08_04ba_odBoxOk 6
      ⟨1024, 1025, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_35 :
    m9t08_04ba_odBoxOk 6
      ⟨1025, 1027, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_36 :
    m9t08_04ba_odBoxOk 6
      ⟨1027, 1029, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_37 :
    m9t08_04ba_odBoxOk 6
      ⟨1029, 1031, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_38 :
    m9t08_04ba_odBoxOk 6
      ⟨1031, 1033, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_39 :
    m9t08_04ba_odBoxOk 6
      ⟨1033, 1035, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_40 :
    m9t08_04ba_odBoxOk 6
      ⟨1035, 1039, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_41 :
    m9t08_04ba_odBoxOk 6
      ⟨1039, 1043, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_42 :
    m9t08_04ba_odBoxOk 6
      ⟨1043, 1047, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_43 :
    m9t08_04ba_odBoxOk 6
      ⟨1047, 1051, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_44 :
    m9t08_04ba_odBoxOk 6
      ⟨1051, 1055, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_45 :
    m9t08_04ba_odBoxOk 6
      ⟨1055, 1059, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_46 :
    m9t08_04ba_odBoxOk 6
      ⟨1059, 1063, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_47 :
    m9t08_04ba_odBoxOk 6
      ⟨1063, 1067, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_48 :
    m9t08_04ba_odBoxOk 6
      ⟨1067, 1075, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_49 :
    m9t08_04ba_odBoxOk 6
      ⟨1075, 1083, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_50 :
    m9t08_04ba_odBoxOk 6
      ⟨1083, 1091, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_51 :
    m9t08_04ba_odBoxOk 6
      ⟨1091, 1099, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_52 :
    m9t08_04ba_odBoxOk 6
      ⟨1099, 1107, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_53 :
    m9t08_04ba_odBoxOk 6
      ⟨1107, 1115, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_54 :
    m9t08_04ba_odBoxOk 6
      ⟨1115, 1123, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_55 :
    m9t08_04ba_odBoxOk 6
      ⟨1123, 1131, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_56 :
    m9t08_04ba_odBoxOk 6
      ⟨1131, 1139, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_57 :
    m9t08_04ba_odBoxOk 6
      ⟨1139, 1147, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_58 :
    m9t08_04ba_odBoxOk 6
      ⟨1147, 1155, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_59 :
    m9t08_04ba_odBoxOk 6
      ⟨1155, 1163, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_60 :
    m9t08_04ba_odBoxOk 6
      ⟨1163, 1171, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_61 :
    m9t08_04ba_odBoxOk 6
      ⟨1171, 1179, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_62 :
    m9t08_04ba_odBoxOk 6
      ⟨1179, 1187, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_63 :
    m9t08_04ba_odBoxOk 6
      ⟨1187, 1195, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_64 :
    m9t08_04ba_odBoxOk 6
      ⟨1195, 1203, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_65 :
    m9t08_04ba_odBoxOk 6
      ⟨1203, 1211, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_66 :
    m9t08_04ba_odBoxOk 6
      ⟨1211, 1219, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_67 :
    m9t08_04ba_odBoxOk 6
      ⟨1219, 1227, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_68 :
    m9t08_04ba_odBoxOk 6
      ⟨1227, 1235, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_69 :
    m9t08_04ba_odBoxOk 6
      ⟨1235, 1243, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_70 :
    m9t08_04ba_odBoxOk 6
      ⟨1243, 1251, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_71 :
    m9t08_04ba_odBoxOk 6
      ⟨1251, 1259, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_72 :
    m9t08_04ba_odBoxOk 6
      ⟨1259, 1267, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_73 :
    m9t08_04ba_odBoxOk 6
      ⟨1267, 1275, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_74 :
    m9t08_04ba_odBoxOk 6
      ⟨1275, 1283, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_75 :
    m9t08_04ba_odBoxOk 6
      ⟨1283, 1291, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_76 :
    m9t08_04ba_odBoxOk 6
      ⟨1291, 1299, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_77 :
    m9t08_04ba_odBoxOk 6
      ⟨1299, 1307, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_78 :
    m9t08_04ba_odBoxOk 6
      ⟨1307, 1315, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_79 :
    m9t08_04ba_odBoxOk 6
      ⟨1315, 1323, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_80 :
    m9t08_04ba_odBoxOk 6
      ⟨1323, 1331, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_81 :
    m9t08_04ba_odBoxOk 6
      ⟨1331, 1339, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_82 :
    m9t08_04ba_odBoxOk 6
      ⟨1339, 1347, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_83 :
    m9t08_04ba_odBoxOk 6
      ⟨1347, 1355, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_84 :
    m9t08_04ba_odBoxOk 6
      ⟨1355, 1363, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_85 :
    m9t08_04ba_odBoxOk 6
      ⟨1363, 1371, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_86 :
    m9t08_04ba_odBoxOk 6
      ⟨1371, 1379, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_87 :
    m9t08_04ba_odBoxOk 6
      ⟨1379, 1387, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_88 :
    m9t08_04ba_odBoxOk 6
      ⟨1387, 1395, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_89 :
    m9t08_04ba_odBoxOk 6
      ⟨1395, 1399, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_90 :
    m9t08_04ba_odBoxOk 6
      ⟨1399, 1403, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_91 :
    m9t08_04ba_odBoxOk 6
      ⟨1403, 1407, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_92 :
    m9t08_04ba_odBoxOk 6
      ⟨1407, 1411, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_93 :
    m9t08_04ba_odBoxOk 6
      ⟨1411, 1415, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_94 :
    m9t08_04ba_odBoxOk 6
      ⟨1415, 1419, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_95 :
    m9t08_04ba_odBoxOk 6
      ⟨1419, 1423, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_96 :
    m9t08_04ba_odBoxOk 6
      ⟨1423, 1427, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_97 :
    m9t08_04ba_odBoxOk 6
      ⟨1427, 1431, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_98 :
    m9t08_04ba_odBoxOk 6
      ⟨1431, 1435, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_99 :
    m9t08_04ba_odBoxOk 6
      ⟨1435, 1439, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_100 :
    m9t08_04ba_odBoxOk 6
      ⟨1439, 1443, 128, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_101 :
    m9t08_04ba_odBoxOk 6
      ⟨1443, 1445, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_102 :
    m9t08_04ba_odBoxOk 6
      ⟨1445, 1447, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_103 :
    m9t08_04ba_odBoxOk 6
      ⟨1447, 1449, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_104 :
    m9t08_04ba_odBoxOk 6
      ⟨1449, 1451, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_105 :
    m9t08_04ba_odBoxOk 6
      ⟨1451, 1453, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_106 :
    m9t08_04ba_odBoxOk 6
      ⟨1453, 1455, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_107 :
    m9t08_04ba_odBoxOk 6
      ⟨1455, 1457, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_108 :
    m9t08_04ba_odBoxOk 6
      ⟨1457, 1459, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_109 :
    m9t08_04ba_odBoxOk 6
      ⟨1459, 1461, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_110 :
    m9t08_04ba_odBoxOk 6
      ⟨1461, 1465, 128, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_111 :
    m9t08_04ba_odBoxOk 6
      ⟨1465, 1469, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_112 :
    m9t08_04ba_odBoxOk 6
      ⟨1469, 1473, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_113 :
    m9t08_04ba_odBoxOk 6
      ⟨1473, 1477, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_114 :
    m9t08_04ba_odBoxOk 6
      ⟨1477, 1481, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_115 :
    m9t08_04ba_odBoxOk 6
      ⟨1481, 1485, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_116 :
    m9t08_04ba_odBoxOk 6
      ⟨1485, 1489, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_117 :
    m9t08_04ba_odBoxOk 6
      ⟨1489, 1493, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_118 :
    m9t08_04ba_odBoxOk 6
      ⟨1493, 1497, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_119 :
    m9t08_04ba_odBoxOk 6
      ⟨1497, 1501, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_120 :
    m9t08_04ba_odBoxOk 6
      ⟨1501, 1509, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_121 :
    m9t08_04ba_odBoxOk 6
      ⟨1509, 1517, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_122 :
    m9t08_04ba_odBoxOk 6
      ⟨1517, 1525, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_123 :
    m9t08_04ba_odBoxOk 6
      ⟨1525, 1533, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_124 :
    m9t08_04ba_odBoxOk 6
      ⟨1533, 1541, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_125 :
    m9t08_04ba_odBoxOk 6
      ⟨1541, 1549, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_126 :
    m9t08_04ba_odBoxOk 6
      ⟨1549, 1557, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_127 :
    m9t08_04ba_odBoxOk 6
      ⟨1557, 1565, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_128 :
    m9t08_04ba_odBoxOk 6
      ⟨1565, 1573, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_129 :
    m9t08_04ba_odBoxOk 6
      ⟨1573, 1581, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_130 :
    m9t08_04ba_odBoxOk 6
      ⟨1581, 1597, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_131 :
    m9t08_04ba_odBoxOk 6
      ⟨1597, 1613, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_132 :
    m9t08_04ba_odBoxOk 6
      ⟨1613, 1629, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_133 :
    m9t08_04ba_odBoxOk 6
      ⟨1629, 1645, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_134 :
    m9t08_04ba_odBoxOk 6
      ⟨1645, 1661, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_135 :
    m9t08_04ba_odBoxOk 6
      ⟨1661, 1677, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_136 :
    m9t08_04ba_odBoxOk 6
      ⟨1677, 1693, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_137 :
    m9t08_04ba_odBoxOk 6
      ⟨1693, 1709, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_138 :
    m9t08_04ba_odBoxOk 6
      ⟨1709, 1725, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_139 :
    m9t08_04ba_odBoxOk 6
      ⟨1725, 1741, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_140 :
    m9t08_04ba_odBoxOk 6
      ⟨1741, 1757, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_141 :
    m9t08_04ba_odBoxOk 6
      ⟨1757, 1789, 128, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_142 :
    m9t08_04ba_odBoxOk 6
      ⟨1789, 1821, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_143 :
    m9t08_04ba_odBoxOk 6
      ⟨1821, 1853, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_144 :
    m9t08_04ba_odBoxOk 6
      ⟨1853, 1885, 128, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_145 :
    m9t08_04ba_odBoxOk 6
      ⟨1885, 1917, 128, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_146 :
    m9t08_04ba_odBoxOk 6
      ⟨1917, 1949, 128, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_147 :
    m9t08_04ba_odBoxOk 6
      ⟨1949, 1981, 128, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_148 :
    m9t08_04ba_odBoxOk 6
      ⟨1981, 2013, 128, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_149 :
    m9t08_04ba_odBoxOk 6
      ⟨2013, 2045, 128, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_150 :
    m9t08_04ba_odBoxOk 6
      ⟨2045, 2077, 128, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_151 :
    m9t08_04ba_odBoxOk 6
      ⟨2077, 2109, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_152 :
    m9t08_04ba_odBoxOk 6
      ⟨2109, 2141, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_153 :
    m9t08_04ba_odBoxOk 6
      ⟨2141, 2173, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_154 :
    m9t08_04ba_odBoxOk 6
      ⟨2173, 2237, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_155 :
    m9t08_04ba_odBoxOk 6
      ⟨2237, 2301, 128, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_156 :
    m9t08_04ba_odBoxOk 6
      ⟨2301, 2365, 128, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_157 :
    m9t08_04ba_odBoxOk 6
      ⟨2365, 2429, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_158 :
    m9t08_04ba_odBoxOk 6
      ⟨2429, 2493, 128, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_159 :
    m9t08_04ba_odBoxOk 6
      ⟨2493, 2557, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_160 :
    m9t08_04ba_odBoxOk 6
      ⟨2557, 2621, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_161 :
    m9t08_04ba_odBoxOk 6
      ⟨2621, 2685, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_162 :
    m9t08_04ba_odBoxOk 6
      ⟨2685, 2749, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_163 :
    m9t08_04ba_odBoxOk 6
      ⟨2749, 2813, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_164 :
    m9t08_04ba_odBoxOk 6
      ⟨2813, 2877, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_165 :
    m9t08_04ba_odBoxOk 6
      ⟨2877, 2941, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_166 :
    m9t08_04ba_odBoxOk 6
      ⟨2941, 3005, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_167 :
    m9t08_04ba_odBoxOk 6
      ⟨3005, 3069, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_168 :
    m9t08_04ba_odBoxOk 6
      ⟨3069, 3133, 128, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_169 :
    m9t08_04ba_odBoxOk 6
      ⟨3133, 3261, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_170 :
    m9t08_04ba_odBoxOk 6
      ⟨3261, 3389, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_171 :
    m9t08_04ba_odBoxOk 6
      ⟨3389, 3517, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_172 :
    m9t08_04ba_odBoxOk 6
      ⟨3517, 3645, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_173 :
    m9t08_04ba_odBoxOk 6
      ⟨3645, 3773, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_174 :
    m9t08_04ba_odBoxOk 6
      ⟨3773, 3901, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_175 :
    m9t08_04ba_odBoxOk 6
      ⟨3901, 4029, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_176 :
    m9t08_04ba_odBoxOk 6
      ⟨4029, 4157, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_177 :
    m9t08_04ba_odBoxOk 6
      ⟨4157, 4285, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_178 :
    m9t08_04ba_odBoxOk 6
      ⟨4285, 4413, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_179 :
    m9t08_04ba_odBoxOk 6
      ⟨4413, 4541, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_180 :
    m9t08_04ba_odBoxOk 6
      ⟨4541, 4669, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_181 :
    m9t08_04ba_odBoxOk 6
      ⟨4669, 4797, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_182 :
    m9t08_04ba_odBoxOk 6
      ⟨4797, 4925, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_183 :
    m9t08_04ba_odBoxOk 6
      ⟨4925, 5053, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_184 :
    m9t08_04ba_odBoxOk 6
      ⟨5053, 5181, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_185 :
    m9t08_04ba_odBoxOk 6
      ⟨5181, 5309, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_186 :
    m9t08_04ba_odBoxOk 6
      ⟨5309, 5437, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_187 :
    m9t08_04ba_odBoxOk 6
      ⟨5437, 5693, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_188 :
    m9t08_04ba_odBoxOk 6
      ⟨5693, 5949, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_189 :
    m9t08_04ba_odBoxOk 6
      ⟨5949, 6205, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_190 :
    m9t08_04ba_odBoxOk 6
      ⟨6205, 6461, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_191 :
    m9t08_04ba_odBoxOk 6
      ⟨6461, 6717, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_192 :
    m9t08_04ba_odBoxOk 6
      ⟨6717, 6973, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_193 :
    m9t08_04ba_odBoxOk 6
      ⟨6973, 7229, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_194 :
    m9t08_04ba_odBoxOk 6
      ⟨14458, 14909, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_195 :
    m9t08_04ba_odBoxOk 6
      ⟨14909, 15360, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 6
      60 1
      1163 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 6
      60 1
      7 1 (m9t08_04ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_59 <|
  hr
private theorem m9t08_04ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 6
      60 1
      1501 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 6
      60 1
      1163 128 (m9t08_04ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_119 <|
  hr
private theorem m9t08_04ba_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 6
      60 1
      4541 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 6
      60 1
      1501 128 (m9t08_04ba_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_179 <|
  hr
private theorem m9t08_04ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 6
      60 1
      4541 128 m9t08_04ba_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od6_195 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_04ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 6
      60 1
      7 1 m9t08_04ba_od6_boxes = true :=
  m9t08_04ba_od6_ok_s0 <|
  m9t08_04ba_od6_ok_s1 <|
  m9t08_04ba_od6_ok_s2 <|
  m9t08_04ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
