/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.51675]x[1.365469,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9aaa_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07bba_od6_0 :
    m9aaa_07bba_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_1 :
    m9aaa_07bba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_2 :
    m9aaa_07bba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_3 :
    m9aaa_07bba_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_4 :
    m9aaa_07bba_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_5 :
    m9aaa_07bba_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_6 :
    m9aaa_07bba_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_7 :
    m9aaa_07bba_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_8 :
    m9aaa_07bba_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_9 :
    m9aaa_07bba_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_10 :
    m9aaa_07bba_odBoxOk 6
      ⟨239, 240, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_11 :
    m9aaa_07bba_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_12 :
    m9aaa_07bba_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_13 :
    m9aaa_07bba_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_14 :
    m9aaa_07bba_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_15 :
    m9aaa_07bba_odBoxOk 6
      ⟨484, 485, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_16 :
    m9aaa_07bba_odBoxOk 6
      ⟨485, 486, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_17 :
    m9aaa_07bba_odBoxOk 6
      ⟨972, 973, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_18 :
    m9aaa_07bba_odBoxOk 6
      ⟨973, 974, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_19 :
    m9aaa_07bba_odBoxOk 6
      ⟨974, 975, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_20 :
    m9aaa_07bba_odBoxOk 6
      ⟨975, 976, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_21 :
    m9aaa_07bba_odBoxOk 6
      ⟨976, 977, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_22 :
    m9aaa_07bba_odBoxOk 6
      ⟨977, 978, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_23 :
    m9aaa_07bba_odBoxOk 6
      ⟨978, 979, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_24 :
    m9aaa_07bba_odBoxOk 6
      ⟨979, 980, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_25 :
    m9aaa_07bba_odBoxOk 6
      ⟨980, 981, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_26 :
    m9aaa_07bba_odBoxOk 6
      ⟨981, 983, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_27 :
    m9aaa_07bba_odBoxOk 6
      ⟨983, 985, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_28 :
    m9aaa_07bba_odBoxOk 6
      ⟨985, 987, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_29 :
    m9aaa_07bba_odBoxOk 6
      ⟨987, 989, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_30 :
    m9aaa_07bba_odBoxOk 6
      ⟨989, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_31 :
    m9aaa_07bba_odBoxOk 6
      ⟨991, 993, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_32 :
    m9aaa_07bba_odBoxOk 6
      ⟨993, 995, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_33 :
    m9aaa_07bba_odBoxOk 6
      ⟨995, 999, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_34 :
    m9aaa_07bba_odBoxOk 6
      ⟨999, 1003, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_35 :
    m9aaa_07bba_odBoxOk 6
      ⟨1003, 1007, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_36 :
    m9aaa_07bba_odBoxOk 6
      ⟨1007, 1011, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_37 :
    m9aaa_07bba_odBoxOk 6
      ⟨1011, 1015, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_38 :
    m9aaa_07bba_odBoxOk 6
      ⟨1015, 1019, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_39 :
    m9aaa_07bba_odBoxOk 6
      ⟨1019, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_40 :
    m9aaa_07bba_odBoxOk 6
      ⟨1023, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_41 :
    m9aaa_07bba_odBoxOk 6
      ⟨1027, 1031, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_42 :
    m9aaa_07bba_odBoxOk 6
      ⟨1031, 1039, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_43 :
    m9aaa_07bba_odBoxOk 6
      ⟨1039, 1047, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_44 :
    m9aaa_07bba_odBoxOk 6
      ⟨1047, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_45 :
    m9aaa_07bba_odBoxOk 6
      ⟨1055, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_46 :
    m9aaa_07bba_odBoxOk 6
      ⟨1063, 1071, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_47 :
    m9aaa_07bba_odBoxOk 6
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_48 :
    m9aaa_07bba_odBoxOk 6
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_49 :
    m9aaa_07bba_odBoxOk 6
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_50 :
    m9aaa_07bba_odBoxOk 6
      ⟨1095, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_51 :
    m9aaa_07bba_odBoxOk 6
      ⟨1103, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_52 :
    m9aaa_07bba_odBoxOk 6
      ⟨1111, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_53 :
    m9aaa_07bba_odBoxOk 6
      ⟨1119, 1127, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_54 :
    m9aaa_07bba_odBoxOk 6
      ⟨1127, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_55 :
    m9aaa_07bba_odBoxOk 6
      ⟨1135, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_56 :
    m9aaa_07bba_odBoxOk 6
      ⟨1143, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_57 :
    m9aaa_07bba_odBoxOk 6
      ⟨1151, 1159, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_58 :
    m9aaa_07bba_odBoxOk 6
      ⟨1159, 1167, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_59 :
    m9aaa_07bba_odBoxOk 6
      ⟨1167, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_60 :
    m9aaa_07bba_odBoxOk 6
      ⟨1175, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_61 :
    m9aaa_07bba_odBoxOk 6
      ⟨1183, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_62 :
    m9aaa_07bba_odBoxOk 6
      ⟨1191, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_63 :
    m9aaa_07bba_odBoxOk 6
      ⟨1199, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_64 :
    m9aaa_07bba_odBoxOk 6
      ⟨1207, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_65 :
    m9aaa_07bba_odBoxOk 6
      ⟨1215, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_66 :
    m9aaa_07bba_odBoxOk 6
      ⟨1223, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_67 :
    m9aaa_07bba_odBoxOk 6
      ⟨1231, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_68 :
    m9aaa_07bba_odBoxOk 6
      ⟨1239, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_69 :
    m9aaa_07bba_odBoxOk 6
      ⟨1247, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_70 :
    m9aaa_07bba_odBoxOk 6
      ⟨1255, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_71 :
    m9aaa_07bba_odBoxOk 6
      ⟨1263, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_72 :
    m9aaa_07bba_odBoxOk 6
      ⟨1271, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_73 :
    m9aaa_07bba_odBoxOk 6
      ⟨1279, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_74 :
    m9aaa_07bba_odBoxOk 6
      ⟨1287, 1295, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_75 :
    m9aaa_07bba_odBoxOk 6
      ⟨1295, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_76 :
    m9aaa_07bba_odBoxOk 6
      ⟨1303, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_77 :
    m9aaa_07bba_odBoxOk 6
      ⟨1311, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_78 :
    m9aaa_07bba_odBoxOk 6
      ⟨1319, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_79 :
    m9aaa_07bba_odBoxOk 6
      ⟨1327, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_80 :
    m9aaa_07bba_odBoxOk 6
      ⟨1335, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_81 :
    m9aaa_07bba_odBoxOk 6
      ⟨1343, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_82 :
    m9aaa_07bba_odBoxOk 6
      ⟨1351, 1359, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_83 :
    m9aaa_07bba_odBoxOk 6
      ⟨1359, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_84 :
    m9aaa_07bba_odBoxOk 6
      ⟨1367, 1375, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_85 :
    m9aaa_07bba_odBoxOk 6
      ⟨1375, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_86 :
    m9aaa_07bba_odBoxOk 6
      ⟨1383, 1391, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_87 :
    m9aaa_07bba_odBoxOk 6
      ⟨1391, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_88 :
    m9aaa_07bba_odBoxOk 6
      ⟨1399, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_89 :
    m9aaa_07bba_odBoxOk 6
      ⟨1407, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_90 :
    m9aaa_07bba_odBoxOk 6
      ⟨1415, 1423, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_91 :
    m9aaa_07bba_odBoxOk 6
      ⟨1423, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_92 :
    m9aaa_07bba_odBoxOk 6
      ⟨1431, 1439, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_93 :
    m9aaa_07bba_odBoxOk 6
      ⟨1439, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_94 :
    m9aaa_07bba_odBoxOk 6
      ⟨1447, 1455, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_95 :
    m9aaa_07bba_odBoxOk 6
      ⟨1455, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_96 :
    m9aaa_07bba_odBoxOk 6
      ⟨1463, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_97 :
    m9aaa_07bba_odBoxOk 6
      ⟨1471, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_98 :
    m9aaa_07bba_odBoxOk 6
      ⟨1479, 1487, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_99 :
    m9aaa_07bba_odBoxOk 6
      ⟨1487, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_100 :
    m9aaa_07bba_odBoxOk 6
      ⟨1495, 1503, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_101 :
    m9aaa_07bba_odBoxOk 6
      ⟨1503, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_102 :
    m9aaa_07bba_odBoxOk 6
      ⟨1511, 1519, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_103 :
    m9aaa_07bba_odBoxOk 6
      ⟨1519, 1527, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_104 :
    m9aaa_07bba_odBoxOk 6
      ⟨1527, 1535, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_105 :
    m9aaa_07bba_odBoxOk 6
      ⟨1535, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_106 :
    m9aaa_07bba_odBoxOk 6
      ⟨1543, 1551, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_107 :
    m9aaa_07bba_odBoxOk 6
      ⟨1551, 1559, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_108 :
    m9aaa_07bba_odBoxOk 6
      ⟨1559, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_109 :
    m9aaa_07bba_odBoxOk 6
      ⟨1567, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_110 :
    m9aaa_07bba_odBoxOk 6
      ⟨1575, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_111 :
    m9aaa_07bba_odBoxOk 6
      ⟨1583, 1591, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_112 :
    m9aaa_07bba_odBoxOk 6
      ⟨1591, 1599, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_113 :
    m9aaa_07bba_odBoxOk 6
      ⟨1599, 1607, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_114 :
    m9aaa_07bba_odBoxOk 6
      ⟨1607, 1615, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_115 :
    m9aaa_07bba_odBoxOk 6
      ⟨1615, 1631, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_116 :
    m9aaa_07bba_odBoxOk 6
      ⟨1631, 1647, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_117 :
    m9aaa_07bba_odBoxOk 6
      ⟨1647, 1663, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_118 :
    m9aaa_07bba_odBoxOk 6
      ⟨1663, 1679, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_119 :
    m9aaa_07bba_odBoxOk 6
      ⟨1679, 1695, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_120 :
    m9aaa_07bba_odBoxOk 6
      ⟨1695, 1711, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_121 :
    m9aaa_07bba_odBoxOk 6
      ⟨1711, 1727, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_122 :
    m9aaa_07bba_odBoxOk 6
      ⟨1727, 1743, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_123 :
    m9aaa_07bba_odBoxOk 6
      ⟨1743, 1759, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_124 :
    m9aaa_07bba_odBoxOk 6
      ⟨1759, 1775, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_125 :
    m9aaa_07bba_odBoxOk 6
      ⟨1775, 1791, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_126 :
    m9aaa_07bba_odBoxOk 6
      ⟨1791, 1807, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_127 :
    m9aaa_07bba_odBoxOk 6
      ⟨1807, 1823, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_128 :
    m9aaa_07bba_odBoxOk 6
      ⟨1823, 1839, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_129 :
    m9aaa_07bba_odBoxOk 6
      ⟨1839, 1855, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_130 :
    m9aaa_07bba_odBoxOk 6
      ⟨1855, 1871, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_131 :
    m9aaa_07bba_odBoxOk 6
      ⟨1871, 1903, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_132 :
    m9aaa_07bba_odBoxOk 6
      ⟨1903, 1935, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_133 :
    m9aaa_07bba_odBoxOk 6
      ⟨1935, 1967, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_134 :
    m9aaa_07bba_odBoxOk 6
      ⟨1967, 1999, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_135 :
    m9aaa_07bba_odBoxOk 6
      ⟨1999, 2031, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_136 :
    m9aaa_07bba_odBoxOk 6
      ⟨2031, 2063, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_137 :
    m9aaa_07bba_odBoxOk 6
      ⟨2063, 2095, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_138 :
    m9aaa_07bba_odBoxOk 6
      ⟨2095, 2127, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_139 :
    m9aaa_07bba_odBoxOk 6
      ⟨2127, 2159, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_140 :
    m9aaa_07bba_odBoxOk 6
      ⟨2159, 2191, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_141 :
    m9aaa_07bba_odBoxOk 6
      ⟨2191, 2223, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_142 :
    m9aaa_07bba_odBoxOk 6
      ⟨2223, 2255, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_143 :
    m9aaa_07bba_odBoxOk 6
      ⟨2255, 2287, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_144 :
    m9aaa_07bba_odBoxOk 6
      ⟨2287, 2319, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_145 :
    m9aaa_07bba_odBoxOk 6
      ⟨2319, 2351, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_146 :
    m9aaa_07bba_odBoxOk 6
      ⟨2351, 2415, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_147 :
    m9aaa_07bba_odBoxOk 6
      ⟨2415, 2479, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_148 :
    m9aaa_07bba_odBoxOk 6
      ⟨2479, 2543, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_149 :
    m9aaa_07bba_odBoxOk 6
      ⟨2543, 2607, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_150 :
    m9aaa_07bba_odBoxOk 6
      ⟨2607, 2671, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_151 :
    m9aaa_07bba_odBoxOk 6
      ⟨2671, 2735, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_152 :
    m9aaa_07bba_odBoxOk 6
      ⟨2735, 2799, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_153 :
    m9aaa_07bba_odBoxOk 6
      ⟨2799, 2863, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_154 :
    m9aaa_07bba_odBoxOk 6
      ⟨2863, 2927, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_155 :
    m9aaa_07bba_odBoxOk 6
      ⟨2927, 2991, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_156 :
    m9aaa_07bba_odBoxOk 6
      ⟨2991, 3055, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_157 :
    m9aaa_07bba_odBoxOk 6
      ⟨3055, 3119, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_158 :
    m9aaa_07bba_odBoxOk 6
      ⟨3119, 3183, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_159 :
    m9aaa_07bba_odBoxOk 6
      ⟨3183, 3247, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_160 :
    m9aaa_07bba_odBoxOk 6
      ⟨3247, 3311, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_161 :
    m9aaa_07bba_odBoxOk 6
      ⟨3311, 3439, 128, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_162 :
    m9aaa_07bba_odBoxOk 6
      ⟨3439, 3567, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_163 :
    m9aaa_07bba_odBoxOk 6
      ⟨3567, 3695, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_164 :
    m9aaa_07bba_odBoxOk 6
      ⟨3695, 3823, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_165 :
    m9aaa_07bba_odBoxOk 6
      ⟨3823, 3951, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_166 :
    m9aaa_07bba_odBoxOk 6
      ⟨3951, 4079, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_167 :
    m9aaa_07bba_odBoxOk 6
      ⟨4079, 4207, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_168 :
    m9aaa_07bba_odBoxOk 6
      ⟨4207, 4335, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_169 :
    m9aaa_07bba_odBoxOk 6
      ⟨4335, 4463, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_170 :
    m9aaa_07bba_odBoxOk 6
      ⟨4463, 4591, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_171 :
    m9aaa_07bba_odBoxOk 6
      ⟨4591, 4719, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_172 :
    m9aaa_07bba_odBoxOk 6
      ⟨4719, 4847, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_173 :
    m9aaa_07bba_odBoxOk 6
      ⟨4847, 4975, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_174 :
    m9aaa_07bba_odBoxOk 6
      ⟨4975, 5103, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_175 :
    m9aaa_07bba_odBoxOk 6
      ⟨5103, 5231, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_176 :
    m9aaa_07bba_odBoxOk 6
      ⟨5231, 5359, 128, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_177 :
    m9aaa_07bba_odBoxOk 6
      ⟨5359, 5615, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_178 :
    m9aaa_07bba_odBoxOk 6
      ⟨5615, 5871, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_179 :
    m9aaa_07bba_odBoxOk 6
      ⟨5871, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 6
      48 1
      1175 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 6
      48 1
      7 1 (m9aaa_07bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_59 <|
  hr
private theorem m9aaa_07bba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 6
      48 1
      1695 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 6
      48 1
      1175 128 (m9aaa_07bba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_119 <|
  hr
private theorem m9aaa_07bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 6
      48 1
      1695 128 m9aaa_07bba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od6_179 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_07bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 6
      48 1
      7 1 m9aaa_07bba_od6_boxes = true :=
  m9aaa_07bba_od6_ok_s0 <|
  m9aaa_07bba_od6_ok_s1 <|
  m9aaa_07bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
