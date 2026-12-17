/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04baaCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.518225]x[1.3835,1.383969]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5bl_04baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04baa_od6_0 :
    b5bl_04baa_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_1 :
    b5bl_04baa_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_2 :
    b5bl_04baa_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_3 :
    b5bl_04baa_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_4 :
    b5bl_04baa_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_5 :
    b5bl_04baa_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_6 :
    b5bl_04baa_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_7 :
    b5bl_04baa_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_8 :
    b5bl_04baa_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_9 :
    b5bl_04baa_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_10 :
    b5bl_04baa_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_11 :
    b5bl_04baa_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_12 :
    b5bl_04baa_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_13 :
    b5bl_04baa_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_14 :
    b5bl_04baa_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_15 :
    b5bl_04baa_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_16 :
    b5bl_04baa_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_17 :
    b5bl_04baa_odBoxOk 6
      ⟨489, 490, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_18 :
    b5bl_04baa_odBoxOk 6
      ⟨980, 981, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_19 :
    b5bl_04baa_odBoxOk 6
      ⟨981, 982, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_20 :
    b5bl_04baa_odBoxOk 6
      ⟨982, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_21 :
    b5bl_04baa_odBoxOk 6
      ⟨983, 984, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_22 :
    b5bl_04baa_odBoxOk 6
      ⟨984, 985, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_23 :
    b5bl_04baa_odBoxOk 6
      ⟨985, 986, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_24 :
    b5bl_04baa_odBoxOk 6
      ⟨986, 987, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_25 :
    b5bl_04baa_odBoxOk 6
      ⟨987, 988, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_26 :
    b5bl_04baa_odBoxOk 6
      ⟨988, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_27 :
    b5bl_04baa_odBoxOk 6
      ⟨989, 990, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_28 :
    b5bl_04baa_odBoxOk 6
      ⟨990, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_29 :
    b5bl_04baa_odBoxOk 6
      ⟨991, 993, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_30 :
    b5bl_04baa_odBoxOk 6
      ⟨993, 995, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_31 :
    b5bl_04baa_odBoxOk 6
      ⟨995, 997, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_32 :
    b5bl_04baa_odBoxOk 6
      ⟨997, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_33 :
    b5bl_04baa_odBoxOk 6
      ⟨999, 1001, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_34 :
    b5bl_04baa_odBoxOk 6
      ⟨1001, 1003, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_35 :
    b5bl_04baa_odBoxOk 6
      ⟨1003, 1007, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_36 :
    b5bl_04baa_odBoxOk 6
      ⟨1007, 1011, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_37 :
    b5bl_04baa_odBoxOk 6
      ⟨1011, 1015, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_38 :
    b5bl_04baa_odBoxOk 6
      ⟨1015, 1019, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_39 :
    b5bl_04baa_odBoxOk 6
      ⟨1019, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_40 :
    b5bl_04baa_odBoxOk 6
      ⟨1023, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_41 :
    b5bl_04baa_odBoxOk 6
      ⟨1027, 1031, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_42 :
    b5bl_04baa_odBoxOk 6
      ⟨1031, 1035, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_43 :
    b5bl_04baa_odBoxOk 6
      ⟨1035, 1039, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_44 :
    b5bl_04baa_odBoxOk 6
      ⟨1039, 1043, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_45 :
    b5bl_04baa_odBoxOk 6
      ⟨1043, 1051, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_46 :
    b5bl_04baa_odBoxOk 6
      ⟨1051, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_47 :
    b5bl_04baa_odBoxOk 6
      ⟨1059, 1067, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_48 :
    b5bl_04baa_odBoxOk 6
      ⟨1067, 1075, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_49 :
    b5bl_04baa_odBoxOk 6
      ⟨1075, 1083, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_50 :
    b5bl_04baa_odBoxOk 6
      ⟨1083, 1091, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_51 :
    b5bl_04baa_odBoxOk 6
      ⟨1091, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_52 :
    b5bl_04baa_odBoxOk 6
      ⟨1099, 1107, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_53 :
    b5bl_04baa_odBoxOk 6
      ⟨1107, 1115, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_54 :
    b5bl_04baa_odBoxOk 6
      ⟨1115, 1123, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_55 :
    b5bl_04baa_odBoxOk 6
      ⟨1123, 1131, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_56 :
    b5bl_04baa_odBoxOk 6
      ⟨1131, 1139, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_57 :
    b5bl_04baa_odBoxOk 6
      ⟨1139, 1147, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_58 :
    b5bl_04baa_odBoxOk 6
      ⟨1147, 1155, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_59 :
    b5bl_04baa_odBoxOk 6
      ⟨1155, 1163, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_60 :
    b5bl_04baa_odBoxOk 6
      ⟨1163, 1171, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_61 :
    b5bl_04baa_odBoxOk 6
      ⟨1171, 1179, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_62 :
    b5bl_04baa_odBoxOk 6
      ⟨1179, 1187, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_63 :
    b5bl_04baa_odBoxOk 6
      ⟨1187, 1195, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_64 :
    b5bl_04baa_odBoxOk 6
      ⟨1195, 1203, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_65 :
    b5bl_04baa_odBoxOk 6
      ⟨1203, 1211, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_66 :
    b5bl_04baa_odBoxOk 6
      ⟨1211, 1219, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_67 :
    b5bl_04baa_odBoxOk 6
      ⟨1219, 1227, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_68 :
    b5bl_04baa_odBoxOk 6
      ⟨1227, 1235, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_69 :
    b5bl_04baa_odBoxOk 6
      ⟨1235, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_70 :
    b5bl_04baa_odBoxOk 6
      ⟨1243, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_71 :
    b5bl_04baa_odBoxOk 6
      ⟨1251, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_72 :
    b5bl_04baa_odBoxOk 6
      ⟨1259, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_73 :
    b5bl_04baa_odBoxOk 6
      ⟨1267, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_74 :
    b5bl_04baa_odBoxOk 6
      ⟨1275, 1283, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_75 :
    b5bl_04baa_odBoxOk 6
      ⟨1283, 1291, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_76 :
    b5bl_04baa_odBoxOk 6
      ⟨1291, 1299, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_77 :
    b5bl_04baa_odBoxOk 6
      ⟨1299, 1307, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_78 :
    b5bl_04baa_odBoxOk 6
      ⟨1307, 1315, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_79 :
    b5bl_04baa_odBoxOk 6
      ⟨1315, 1323, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_80 :
    b5bl_04baa_odBoxOk 6
      ⟨1323, 1331, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_81 :
    b5bl_04baa_odBoxOk 6
      ⟨1331, 1339, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_82 :
    b5bl_04baa_odBoxOk 6
      ⟨1339, 1347, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_83 :
    b5bl_04baa_odBoxOk 6
      ⟨1347, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_84 :
    b5bl_04baa_odBoxOk 6
      ⟨1355, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_85 :
    b5bl_04baa_odBoxOk 6
      ⟨1363, 1371, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_86 :
    b5bl_04baa_odBoxOk 6
      ⟨1371, 1379, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_87 :
    b5bl_04baa_odBoxOk 6
      ⟨1379, 1387, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_88 :
    b5bl_04baa_odBoxOk 6
      ⟨1387, 1395, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_89 :
    b5bl_04baa_odBoxOk 6
      ⟨1395, 1403, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_90 :
    b5bl_04baa_odBoxOk 6
      ⟨1403, 1411, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_91 :
    b5bl_04baa_odBoxOk 6
      ⟨1411, 1419, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_92 :
    b5bl_04baa_odBoxOk 6
      ⟨1419, 1427, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_93 :
    b5bl_04baa_odBoxOk 6
      ⟨1427, 1435, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_94 :
    b5bl_04baa_odBoxOk 6
      ⟨1435, 1443, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_95 :
    b5bl_04baa_odBoxOk 6
      ⟨1443, 1451, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_96 :
    b5bl_04baa_odBoxOk 6
      ⟨1451, 1459, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_97 :
    b5bl_04baa_odBoxOk 6
      ⟨1459, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_98 :
    b5bl_04baa_odBoxOk 6
      ⟨1463, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_99 :
    b5bl_04baa_odBoxOk 6
      ⟨1467, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_100 :
    b5bl_04baa_odBoxOk 6
      ⟨1471, 1475, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_101 :
    b5bl_04baa_odBoxOk 6
      ⟨1475, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_102 :
    b5bl_04baa_odBoxOk 6
      ⟨1479, 1483, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_103 :
    b5bl_04baa_odBoxOk 6
      ⟨1483, 1487, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_104 :
    b5bl_04baa_odBoxOk 6
      ⟨1487, 1491, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_105 :
    b5bl_04baa_odBoxOk 6
      ⟨1491, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_106 :
    b5bl_04baa_odBoxOk 6
      ⟨1495, 1503, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_107 :
    b5bl_04baa_odBoxOk 6
      ⟨1503, 1511, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_108 :
    b5bl_04baa_odBoxOk 6
      ⟨1511, 1519, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_109 :
    b5bl_04baa_odBoxOk 6
      ⟨1519, 1527, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_110 :
    b5bl_04baa_odBoxOk 6
      ⟨1527, 1535, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_111 :
    b5bl_04baa_odBoxOk 6
      ⟨1535, 1543, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_112 :
    b5bl_04baa_odBoxOk 6
      ⟨1543, 1551, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_113 :
    b5bl_04baa_odBoxOk 6
      ⟨1551, 1559, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_114 :
    b5bl_04baa_odBoxOk 6
      ⟨1559, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_115 :
    b5bl_04baa_odBoxOk 6
      ⟨1567, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_116 :
    b5bl_04baa_odBoxOk 6
      ⟨1575, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_117 :
    b5bl_04baa_odBoxOk 6
      ⟨1583, 1591, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_118 :
    b5bl_04baa_odBoxOk 6
      ⟨1591, 1599, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_119 :
    b5bl_04baa_odBoxOk 6
      ⟨1599, 1607, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_120 :
    b5bl_04baa_odBoxOk 6
      ⟨1607, 1615, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_121 :
    b5bl_04baa_odBoxOk 6
      ⟨1615, 1623, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_122 :
    b5bl_04baa_odBoxOk 6
      ⟨1623, 1631, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_123 :
    b5bl_04baa_odBoxOk 6
      ⟨1631, 1647, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_124 :
    b5bl_04baa_odBoxOk 6
      ⟨1647, 1663, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_125 :
    b5bl_04baa_odBoxOk 6
      ⟨1663, 1679, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_126 :
    b5bl_04baa_odBoxOk 6
      ⟨1679, 1695, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_127 :
    b5bl_04baa_odBoxOk 6
      ⟨1695, 1711, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_128 :
    b5bl_04baa_odBoxOk 6
      ⟨1711, 1727, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_129 :
    b5bl_04baa_odBoxOk 6
      ⟨1727, 1743, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_130 :
    b5bl_04baa_odBoxOk 6
      ⟨1743, 1759, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_131 :
    b5bl_04baa_odBoxOk 6
      ⟨1759, 1775, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_132 :
    b5bl_04baa_odBoxOk 6
      ⟨1775, 1791, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_133 :
    b5bl_04baa_odBoxOk 6
      ⟨1791, 1807, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_134 :
    b5bl_04baa_odBoxOk 6
      ⟨1807, 1823, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_135 :
    b5bl_04baa_odBoxOk 6
      ⟨1823, 1839, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_136 :
    b5bl_04baa_odBoxOk 6
      ⟨1839, 1855, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_137 :
    b5bl_04baa_odBoxOk 6
      ⟨1855, 1871, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_138 :
    b5bl_04baa_odBoxOk 6
      ⟨1871, 1903, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_139 :
    b5bl_04baa_odBoxOk 6
      ⟨1903, 1935, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_140 :
    b5bl_04baa_odBoxOk 6
      ⟨1935, 1967, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_141 :
    b5bl_04baa_odBoxOk 6
      ⟨1967, 1999, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_142 :
    b5bl_04baa_odBoxOk 6
      ⟨1999, 2031, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_143 :
    b5bl_04baa_odBoxOk 6
      ⟨2031, 2063, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_144 :
    b5bl_04baa_odBoxOk 6
      ⟨2063, 2095, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_145 :
    b5bl_04baa_odBoxOk 6
      ⟨2095, 2127, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_146 :
    b5bl_04baa_odBoxOk 6
      ⟨2127, 2159, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_147 :
    b5bl_04baa_odBoxOk 6
      ⟨2159, 2191, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_148 :
    b5bl_04baa_odBoxOk 6
      ⟨2191, 2223, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_149 :
    b5bl_04baa_odBoxOk 6
      ⟨2223, 2255, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_150 :
    b5bl_04baa_odBoxOk 6
      ⟨2255, 2287, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_151 :
    b5bl_04baa_odBoxOk 6
      ⟨2287, 2319, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_152 :
    b5bl_04baa_odBoxOk 6
      ⟨2319, 2351, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_153 :
    b5bl_04baa_odBoxOk 6
      ⟨2351, 2383, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_154 :
    b5bl_04baa_odBoxOk 6
      ⟨2383, 2447, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_155 :
    b5bl_04baa_odBoxOk 6
      ⟨2447, 2511, 128, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_156 :
    b5bl_04baa_odBoxOk 6
      ⟨2511, 2575, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_157 :
    b5bl_04baa_odBoxOk 6
      ⟨2575, 2639, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_158 :
    b5bl_04baa_odBoxOk 6
      ⟨2639, 2703, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_159 :
    b5bl_04baa_odBoxOk 6
      ⟨2703, 2767, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_160 :
    b5bl_04baa_odBoxOk 6
      ⟨2767, 2831, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_161 :
    b5bl_04baa_odBoxOk 6
      ⟨2831, 2895, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_162 :
    b5bl_04baa_odBoxOk 6
      ⟨2895, 2959, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_163 :
    b5bl_04baa_odBoxOk 6
      ⟨2959, 3023, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_164 :
    b5bl_04baa_odBoxOk 6
      ⟨3023, 3087, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_165 :
    b5bl_04baa_odBoxOk 6
      ⟨3087, 3151, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_166 :
    b5bl_04baa_odBoxOk 6
      ⟨3151, 3215, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_167 :
    b5bl_04baa_odBoxOk 6
      ⟨3215, 3279, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_168 :
    b5bl_04baa_odBoxOk 6
      ⟨3279, 3343, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_169 :
    b5bl_04baa_odBoxOk 6
      ⟨3343, 3407, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_170 :
    b5bl_04baa_odBoxOk 6
      ⟨3407, 3471, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_171 :
    b5bl_04baa_odBoxOk 6
      ⟨3471, 3599, 128, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_172 :
    b5bl_04baa_odBoxOk 6
      ⟨3599, 3727, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_173 :
    b5bl_04baa_odBoxOk 6
      ⟨3727, 3855, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_174 :
    b5bl_04baa_odBoxOk 6
      ⟨3855, 3983, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_175 :
    b5bl_04baa_odBoxOk 6
      ⟨3983, 4111, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_176 :
    b5bl_04baa_odBoxOk 6
      ⟨4111, 4239, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_177 :
    b5bl_04baa_odBoxOk 6
      ⟨4239, 4367, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_178 :
    b5bl_04baa_odBoxOk 6
      ⟨4367, 4495, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_179 :
    b5bl_04baa_odBoxOk 6
      ⟨4495, 4623, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_180 :
    b5bl_04baa_odBoxOk 6
      ⟨4623, 4751, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_181 :
    b5bl_04baa_odBoxOk 6
      ⟨4751, 4879, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_182 :
    b5bl_04baa_odBoxOk 6
      ⟨4879, 5007, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_183 :
    b5bl_04baa_odBoxOk 6
      ⟨5007, 5135, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_184 :
    b5bl_04baa_odBoxOk 6
      ⟨5135, 5263, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_185 :
    b5bl_04baa_odBoxOk 6
      ⟨5263, 5391, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_186 :
    b5bl_04baa_odBoxOk 6
      ⟨5391, 5519, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_187 :
    b5bl_04baa_odBoxOk 6
      ⟨5519, 5647, 128, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_188 :
    b5bl_04baa_odBoxOk 6
      ⟨5647, 5903, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_189 :
    b5bl_04baa_odBoxOk 6
      ⟨5903, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 6
      48 1
      1163 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 6
      48 1
      7 1 (b5bl_04baa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_59 <|
  hr
private theorem b5bl_04baa_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 6
      48 1
      1607 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 6
      48 1
      1163 128 (b5bl_04baa_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_119 <|
  hr
private theorem b5bl_04baa_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 6
      48 1
      4623 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 6
      48 1
      1607 128 (b5bl_04baa_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_179 <|
  hr
private theorem b5bl_04baa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 6
      48 1
      4623 128 b5bl_04baa_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od6_189 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_04baa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 6
      48 1
      7 1 b5bl_04baa_od6_boxes = true :=
  b5bl_04baa_od6_ok_s0 <|
  b5bl_04baa_od6_ok_s1 <|
  b5bl_04baa_od6_ok_s2 <|
  b5bl_04baa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
