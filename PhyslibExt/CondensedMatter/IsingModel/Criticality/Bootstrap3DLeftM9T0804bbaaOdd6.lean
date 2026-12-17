/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_od6_0 :
    m9t08_04bbaa_odBoxOk 6
      ⟨112, 113, 16, 53, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_1 :
    m9t08_04bbaa_odBoxOk 6
      ⟨113, 114, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_2 :
    m9t08_04bbaa_odBoxOk 6
      ⟨114, 115, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_3 :
    m9t08_04bbaa_odBoxOk 6
      ⟨115, 116, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_4 :
    m9t08_04bbaa_odBoxOk 6
      ⟨116, 117, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_5 :
    m9t08_04bbaa_odBoxOk 6
      ⟨117, 118, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_6 :
    m9t08_04bbaa_odBoxOk 6
      ⟨118, 119, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_7 :
    m9t08_04bbaa_odBoxOk 6
      ⟨119, 120, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_8 :
    m9t08_04bbaa_odBoxOk 6
      ⟨240, 241, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_9 :
    m9t08_04bbaa_odBoxOk 6
      ⟨241, 242, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_10 :
    m9t08_04bbaa_odBoxOk 6
      ⟨242, 243, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_11 :
    m9t08_04bbaa_odBoxOk 6
      ⟨243, 244, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_12 :
    m9t08_04bbaa_odBoxOk 6
      ⟨244, 245, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_13 :
    m9t08_04bbaa_odBoxOk 6
      ⟨245, 246, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_14 :
    m9t08_04bbaa_odBoxOk 6
      ⟨246, 247, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_15 :
    m9t08_04bbaa_odBoxOk 6
      ⟨247, 248, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_16 :
    m9t08_04bbaa_odBoxOk 6
      ⟨248, 249, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_17 :
    m9t08_04bbaa_odBoxOk 6
      ⟨249, 250, 32, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_18 :
    m9t08_04bbaa_odBoxOk 6
      ⟨250, 251, 32, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_19 :
    m9t08_04bbaa_odBoxOk 6
      ⟨502, 503, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_20 :
    m9t08_04bbaa_odBoxOk 6
      ⟨503, 504, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_21 :
    m9t08_04bbaa_odBoxOk 6
      ⟨504, 505, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_22 :
    m9t08_04bbaa_odBoxOk 6
      ⟨505, 506, 64, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_23 :
    m9t08_04bbaa_odBoxOk 6
      ⟨506, 507, 64, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_24 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1014, 1015, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_25 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1015, 1016, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_26 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1016, 1017, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_27 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1017, 1018, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_28 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2036, 2037, 256, 59, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_29 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2037, 2038, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_30 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2038, 2039, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_31 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2039, 2040, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_32 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2040, 2041, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_33 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2041, 2042, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_34 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1021, 1022, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_35 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1022, 1023, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_36 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1023, 1024, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_37 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1024, 1025, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_38 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1025, 1027, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_39 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1027, 1029, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_40 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1029, 1031, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_41 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1031, 1033, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_42 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1033, 1035, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_43 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1035, 1039, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_44 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1039, 1043, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_45 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1043, 1047, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_46 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1047, 1051, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_47 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1051, 1055, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_48 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1055, 1059, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_49 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1059, 1063, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_50 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1063, 1067, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_51 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1067, 1075, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_52 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1075, 1083, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_53 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1083, 1091, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_54 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1091, 1099, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_55 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1099, 1107, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_56 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1107, 1115, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_57 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1115, 1123, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_58 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1123, 1131, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_59 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1131, 1139, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_60 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1139, 1147, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_61 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1147, 1155, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_62 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1155, 1163, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_63 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1163, 1171, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_64 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1171, 1179, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_65 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1179, 1187, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_66 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1187, 1195, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_67 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1195, 1203, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_68 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1203, 1211, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_69 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1211, 1219, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_70 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1219, 1227, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_71 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1227, 1235, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_72 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1235, 1243, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_73 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1243, 1251, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_74 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1251, 1259, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_75 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1259, 1267, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_76 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1267, 1275, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_77 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1275, 1283, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_78 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1283, 1291, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_79 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1291, 1299, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_80 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1299, 1307, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_81 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1307, 1315, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_82 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1315, 1323, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_83 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1323, 1331, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_84 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1331, 1339, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_85 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1339, 1347, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_86 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1347, 1355, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_87 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1355, 1363, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_88 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1363, 1371, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_89 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1371, 1379, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_90 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1379, 1387, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_91 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1387, 1395, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_92 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1395, 1399, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_93 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1399, 1403, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_94 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1403, 1407, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_95 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1407, 1411, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_96 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1411, 1415, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_97 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1415, 1419, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_98 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1419, 1423, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_99 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1423, 1427, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_100 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1427, 1431, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_101 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1431, 1435, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_102 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1435, 1439, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_103 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1439, 1441, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_104 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1441, 1443, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_105 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1443, 1445, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_106 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1445, 1447, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_107 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1447, 1449, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_108 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1449, 1451, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_109 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1451, 1453, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_110 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1453, 1455, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_111 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1455, 1457, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_112 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1457, 1459, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_113 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1459, 1461, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_114 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1461, 1463, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_115 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1463, 1467, 128, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_116 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1467, 1471, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_117 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1471, 1475, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_118 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1475, 1479, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_119 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1479, 1483, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_120 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1483, 1487, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_121 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1487, 1491, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_122 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1491, 1495, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_123 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1495, 1499, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_124 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1499, 1507, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_125 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1507, 1515, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_126 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1515, 1523, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_127 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1523, 1531, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_128 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1531, 1539, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_129 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1539, 1547, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_130 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1547, 1555, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_131 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1555, 1563, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_132 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1563, 1571, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_133 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1571, 1579, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_134 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1579, 1595, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_135 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1595, 1611, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_136 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1611, 1627, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_137 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1627, 1643, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_138 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1643, 1659, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_139 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1659, 1675, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_140 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1675, 1691, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_141 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1691, 1707, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_142 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1707, 1723, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_143 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1723, 1739, 128, 47, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_144 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1739, 1755, 128, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_145 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1755, 1771, 128, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_146 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1771, 1803, 128, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_147 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1803, 1835, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_148 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1835, 1867, 128, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_149 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1867, 1899, 128, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_150 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1899, 1931, 128, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_151 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1931, 1963, 128, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_152 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1963, 1995, 128, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_153 :
    m9t08_04bbaa_odBoxOk 6
      ⟨1995, 2027, 128, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_154 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2027, 2059, 128, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_155 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2059, 2091, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_156 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2091, 2123, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_157 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2123, 2155, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_158 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2155, 2187, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_159 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2187, 2251, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_160 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2251, 2315, 128, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_161 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2315, 2379, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_162 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2379, 2443, 128, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_163 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2443, 2507, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_164 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2507, 2571, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_165 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2571, 2635, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_166 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2635, 2699, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_167 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2699, 2763, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_168 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2763, 2827, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_169 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2827, 2891, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_170 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2891, 2955, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_171 :
    m9t08_04bbaa_odBoxOk 6
      ⟨2955, 3019, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_172 :
    m9t08_04bbaa_odBoxOk 6
      ⟨3019, 3083, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_173 :
    m9t08_04bbaa_odBoxOk 6
      ⟨3083, 3147, 128, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_174 :
    m9t08_04bbaa_odBoxOk 6
      ⟨3147, 3275, 128, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_175 :
    m9t08_04bbaa_odBoxOk 6
      ⟨3275, 3403, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_176 :
    m9t08_04bbaa_odBoxOk 6
      ⟨3403, 3531, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_177 :
    m9t08_04bbaa_odBoxOk 6
      ⟨3531, 3659, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_178 :
    m9t08_04bbaa_odBoxOk 6
      ⟨3659, 3787, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_179 :
    m9t08_04bbaa_odBoxOk 6
      ⟨3787, 3915, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_180 :
    m9t08_04bbaa_odBoxOk 6
      ⟨3915, 4043, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_181 :
    m9t08_04bbaa_odBoxOk 6
      ⟨4043, 4171, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_182 :
    m9t08_04bbaa_odBoxOk 6
      ⟨4171, 4299, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_183 :
    m9t08_04bbaa_odBoxOk 6
      ⟨4299, 4427, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_184 :
    m9t08_04bbaa_odBoxOk 6
      ⟨4427, 4555, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_185 :
    m9t08_04bbaa_odBoxOk 6
      ⟨4555, 4683, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_186 :
    m9t08_04bbaa_odBoxOk 6
      ⟨4683, 4811, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_187 :
    m9t08_04bbaa_odBoxOk 6
      ⟨4811, 4939, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_188 :
    m9t08_04bbaa_odBoxOk 6
      ⟨4939, 5067, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_189 :
    m9t08_04bbaa_odBoxOk 6
      ⟨5067, 5195, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_190 :
    m9t08_04bbaa_odBoxOk 6
      ⟨5195, 5323, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_191 :
    m9t08_04bbaa_odBoxOk 6
      ⟨5323, 5451, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_192 :
    m9t08_04bbaa_odBoxOk 6
      ⟨5451, 5707, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_193 :
    m9t08_04bbaa_odBoxOk 6
      ⟨5707, 5963, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_194 :
    m9t08_04bbaa_odBoxOk 6
      ⟨5963, 6219, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_195 :
    m9t08_04bbaa_odBoxOk 6
      ⟨6219, 6475, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_196 :
    m9t08_04bbaa_odBoxOk 6
      ⟨6475, 6731, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_197 :
    m9t08_04bbaa_odBoxOk 6
      ⟨6731, 6987, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_198 :
    m9t08_04bbaa_odBoxOk 6
      ⟨6987, 7243, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_199 :
    m9t08_04bbaa_odBoxOk 6
      ⟨14486, 14923, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_200 :
    m9t08_04bbaa_odBoxOk 6
      ⟨14923, 15360, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 6
      60 1
      1139 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 6
      60 1
      7 1 (m9t08_04bbaa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_59 <|
  hr
private theorem m9t08_04bbaa_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 6
      60 1
      1483 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 6
      60 1
      1139 128 (m9t08_04bbaa_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_119 <|
  hr
private theorem m9t08_04bbaa_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 6
      60 1
      3915 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 6
      60 1
      1483 128 (m9t08_04bbaa_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_179 <|
  hr
private theorem m9t08_04bbaa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 6
      60 1
      3915 128 m9t08_04bbaa_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od6_200 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_04bbaa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 6
      60 1
      7 1 m9t08_04bbaa_od6_boxes = true :=
  m9t08_04bbaa_od6_ok_s0 <|
  m9t08_04bbaa_od6_ok_s1 <|
  m9t08_04bbaa_od6_ok_s2 <|
  m9t08_04bbaa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
