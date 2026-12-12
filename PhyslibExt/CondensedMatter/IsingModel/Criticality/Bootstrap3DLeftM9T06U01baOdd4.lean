/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01baCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.51675]x[1.396,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t06u_01ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01ba_od4_0 :
    m9t06u_01ba_odBoxOk 4
      ⟨160, 161, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_1 :
    m9t06u_01ba_odBoxOk 4
      ⟨161, 163, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_2 :
    m9t06u_01ba_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_3 :
    m9t06u_01ba_odBoxOk 4
      ⟨165, 167, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_4 :
    m9t06u_01ba_odBoxOk 4
      ⟨167, 169, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_5 :
    m9t06u_01ba_odBoxOk 4
      ⟨169, 171, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_6 :
    m9t06u_01ba_odBoxOk 4
      ⟨171, 173, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_7 :
    m9t06u_01ba_odBoxOk 4
      ⟨173, 175, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_8 :
    m9t06u_01ba_odBoxOk 4
      ⟨175, 177, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_9 :
    m9t06u_01ba_odBoxOk 4
      ⟨177, 179, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_10 :
    m9t06u_01ba_odBoxOk 4
      ⟨179, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_11 :
    m9t06u_01ba_odBoxOk 4
      ⟨181, 183, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_12 :
    m9t06u_01ba_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_13 :
    m9t06u_01ba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_14 :
    m9t06u_01ba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_15 :
    m9t06u_01ba_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_16 :
    m9t06u_01ba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_17 :
    m9t06u_01ba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_18 :
    m9t06u_01ba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_19 :
    m9t06u_01ba_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_20 :
    m9t06u_01ba_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_21 :
    m9t06u_01ba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_22 :
    m9t06u_01ba_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_23 :
    m9t06u_01ba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_24 :
    m9t06u_01ba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_25 :
    m9t06u_01ba_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_26 :
    m9t06u_01ba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_27 :
    m9t06u_01ba_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_28 :
    m9t06u_01ba_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_29 :
    m9t06u_01ba_odBoxOk 4
      ⟨781, 782, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_30 :
    m9t06u_01ba_odBoxOk 4
      ⟨782, 783, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_31 :
    m9t06u_01ba_odBoxOk 4
      ⟨783, 784, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_32 :
    m9t06u_01ba_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_33 :
    m9t06u_01ba_odBoxOk 4
      ⟨785, 786, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_34 :
    m9t06u_01ba_odBoxOk 4
      ⟨786, 787, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_35 :
    m9t06u_01ba_odBoxOk 4
      ⟨787, 789, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_36 :
    m9t06u_01ba_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_37 :
    m9t06u_01ba_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_38 :
    m9t06u_01ba_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_39 :
    m9t06u_01ba_odBoxOk 4
      ⟨795, 799, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_40 :
    m9t06u_01ba_odBoxOk 4
      ⟨799, 803, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_41 :
    m9t06u_01ba_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_42 :
    m9t06u_01ba_odBoxOk 4
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_43 :
    m9t06u_01ba_odBoxOk 4
      ⟨811, 815, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_44 :
    m9t06u_01ba_odBoxOk 4
      ⟨815, 823, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_45 :
    m9t06u_01ba_odBoxOk 4
      ⟨823, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_46 :
    m9t06u_01ba_odBoxOk 4
      ⟨831, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_47 :
    m9t06u_01ba_odBoxOk 4
      ⟨839, 847, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_48 :
    m9t06u_01ba_odBoxOk 4
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_49 :
    m9t06u_01ba_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_50 :
    m9t06u_01ba_odBoxOk 4
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_51 :
    m9t06u_01ba_odBoxOk 4
      ⟨871, 879, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_52 :
    m9t06u_01ba_odBoxOk 4
      ⟨879, 895, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_53 :
    m9t06u_01ba_odBoxOk 4
      ⟨895, 911, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_54 :
    m9t06u_01ba_odBoxOk 4
      ⟨911, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_55 :
    m9t06u_01ba_odBoxOk 4
      ⟨927, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_56 :
    m9t06u_01ba_odBoxOk 4
      ⟨943, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_57 :
    m9t06u_01ba_odBoxOk 4
      ⟨959, 975, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_58 :
    m9t06u_01ba_odBoxOk 4
      ⟨975, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_59 :
    m9t06u_01ba_odBoxOk 4
      ⟨991, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_60 :
    m9t06u_01ba_odBoxOk 4
      ⟨1007, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_61 :
    m9t06u_01ba_odBoxOk 4
      ⟨1023, 1039, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_62 :
    m9t06u_01ba_odBoxOk 4
      ⟨1039, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_63 :
    m9t06u_01ba_odBoxOk 4
      ⟨1055, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_64 :
    m9t06u_01ba_odBoxOk 4
      ⟨1071, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_65 :
    m9t06u_01ba_odBoxOk 4
      ⟨1087, 1103, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_66 :
    m9t06u_01ba_odBoxOk 4
      ⟨1103, 1119, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_67 :
    m9t06u_01ba_odBoxOk 4
      ⟨1119, 1135, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_68 :
    m9t06u_01ba_odBoxOk 4
      ⟨1135, 1151, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_69 :
    m9t06u_01ba_odBoxOk 4
      ⟨1151, 1167, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_70 :
    m9t06u_01ba_odBoxOk 4
      ⟨1167, 1183, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_71 :
    m9t06u_01ba_odBoxOk 4
      ⟨1183, 1199, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_72 :
    m9t06u_01ba_odBoxOk 4
      ⟨1199, 1215, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_73 :
    m9t06u_01ba_odBoxOk 4
      ⟨1215, 1231, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_74 :
    m9t06u_01ba_odBoxOk 4
      ⟨1231, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_75 :
    m9t06u_01ba_odBoxOk 4
      ⟨1239, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_76 :
    m9t06u_01ba_odBoxOk 4
      ⟨1247, 1255, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_77 :
    m9t06u_01ba_odBoxOk 4
      ⟨1255, 1263, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_78 :
    m9t06u_01ba_odBoxOk 4
      ⟨1263, 1271, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_79 :
    m9t06u_01ba_odBoxOk 4
      ⟨1271, 1279, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_80 :
    m9t06u_01ba_odBoxOk 4
      ⟨1279, 1287, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_81 :
    m9t06u_01ba_odBoxOk 4
      ⟨1287, 1295, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_82 :
    m9t06u_01ba_odBoxOk 4
      ⟨1295, 1303, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_83 :
    m9t06u_01ba_odBoxOk 4
      ⟨1303, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_84 :
    m9t06u_01ba_odBoxOk 4
      ⟨1311, 1315, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_85 :
    m9t06u_01ba_odBoxOk 4
      ⟨1315, 1319, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_86 :
    m9t06u_01ba_odBoxOk 4
      ⟨1319, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_87 :
    m9t06u_01ba_odBoxOk 4
      ⟨1323, 1327, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_88 :
    m9t06u_01ba_odBoxOk 4
      ⟨1327, 1331, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_89 :
    m9t06u_01ba_odBoxOk 4
      ⟨1331, 1335, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_90 :
    m9t06u_01ba_odBoxOk 4
      ⟨1335, 1339, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_91 :
    m9t06u_01ba_odBoxOk 4
      ⟨1339, 1343, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_92 :
    m9t06u_01ba_odBoxOk 4
      ⟨1343, 1347, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_93 :
    m9t06u_01ba_odBoxOk 4
      ⟨1347, 1351, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_94 :
    m9t06u_01ba_odBoxOk 4
      ⟨1351, 1355, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_95 :
    m9t06u_01ba_odBoxOk 4
      ⟨1355, 1359, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_96 :
    m9t06u_01ba_odBoxOk 4
      ⟨1359, 1363, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_97 :
    m9t06u_01ba_odBoxOk 4
      ⟨1363, 1367, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_98 :
    m9t06u_01ba_odBoxOk 4
      ⟨1367, 1371, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_99 :
    m9t06u_01ba_odBoxOk 4
      ⟨1371, 1375, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_100 :
    m9t06u_01ba_odBoxOk 4
      ⟨1375, 1379, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_101 :
    m9t06u_01ba_odBoxOk 4
      ⟨1379, 1387, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_102 :
    m9t06u_01ba_odBoxOk 4
      ⟨1387, 1395, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_103 :
    m9t06u_01ba_odBoxOk 4
      ⟨1395, 1403, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_104 :
    m9t06u_01ba_odBoxOk 4
      ⟨1403, 1411, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_105 :
    m9t06u_01ba_odBoxOk 4
      ⟨1411, 1419, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_106 :
    m9t06u_01ba_odBoxOk 4
      ⟨1419, 1427, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_107 :
    m9t06u_01ba_odBoxOk 4
      ⟨1427, 1435, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_108 :
    m9t06u_01ba_odBoxOk 4
      ⟨1435, 1443, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_109 :
    m9t06u_01ba_odBoxOk 4
      ⟨1443, 1459, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_110 :
    m9t06u_01ba_odBoxOk 4
      ⟨1459, 1475, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_111 :
    m9t06u_01ba_odBoxOk 4
      ⟨1475, 1491, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_112 :
    m9t06u_01ba_odBoxOk 4
      ⟨1491, 1507, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_113 :
    m9t06u_01ba_odBoxOk 4
      ⟨1507, 1523, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_114 :
    m9t06u_01ba_odBoxOk 4
      ⟨1523, 1539, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_115 :
    m9t06u_01ba_odBoxOk 4
      ⟨1539, 1555, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_116 :
    m9t06u_01ba_odBoxOk 4
      ⟨1555, 1571, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_117 :
    m9t06u_01ba_odBoxOk 4
      ⟨1571, 1587, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_118 :
    m9t06u_01ba_odBoxOk 4
      ⟨1587, 1603, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_119 :
    m9t06u_01ba_odBoxOk 4
      ⟨1603, 1635, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_120 :
    m9t06u_01ba_odBoxOk 4
      ⟨1635, 1667, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_121 :
    m9t06u_01ba_odBoxOk 4
      ⟨1667, 1699, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_122 :
    m9t06u_01ba_odBoxOk 4
      ⟨1699, 1731, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_123 :
    m9t06u_01ba_odBoxOk 4
      ⟨1731, 1763, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_124 :
    m9t06u_01ba_odBoxOk 4
      ⟨1763, 1795, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_125 :
    m9t06u_01ba_odBoxOk 4
      ⟨1795, 1827, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_126 :
    m9t06u_01ba_odBoxOk 4
      ⟨1827, 1859, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_127 :
    m9t06u_01ba_odBoxOk 4
      ⟨1859, 1891, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_128 :
    m9t06u_01ba_odBoxOk 4
      ⟨1891, 1923, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_129 :
    m9t06u_01ba_odBoxOk 4
      ⟨1923, 1955, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_130 :
    m9t06u_01ba_odBoxOk 4
      ⟨1955, 1987, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_131 :
    m9t06u_01ba_odBoxOk 4
      ⟨1987, 2051, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_132 :
    m9t06u_01ba_odBoxOk 4
      ⟨2051, 2115, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_133 :
    m9t06u_01ba_odBoxOk 4
      ⟨2115, 2179, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_134 :
    m9t06u_01ba_odBoxOk 4
      ⟨2179, 2243, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_135 :
    m9t06u_01ba_odBoxOk 4
      ⟨2243, 2307, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_136 :
    m9t06u_01ba_odBoxOk 4
      ⟨2307, 2371, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_137 :
    m9t06u_01ba_odBoxOk 4
      ⟨2371, 2435, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_138 :
    m9t06u_01ba_odBoxOk 4
      ⟨2435, 2499, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_139 :
    m9t06u_01ba_odBoxOk 4
      ⟨2499, 2563, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_140 :
    m9t06u_01ba_odBoxOk 4
      ⟨2563, 2627, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_141 :
    m9t06u_01ba_odBoxOk 4
      ⟨2627, 2691, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_142 :
    m9t06u_01ba_odBoxOk 4
      ⟨2691, 2755, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_143 :
    m9t06u_01ba_odBoxOk 4
      ⟨2755, 2819, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_144 :
    m9t06u_01ba_odBoxOk 4
      ⟨2819, 2883, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_145 :
    m9t06u_01ba_odBoxOk 4
      ⟨2883, 2947, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_146 :
    m9t06u_01ba_odBoxOk 4
      ⟨2947, 3075, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_147 :
    m9t06u_01ba_odBoxOk 4
      ⟨3075, 3203, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_148 :
    m9t06u_01ba_odBoxOk 4
      ⟨3203, 3331, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_149 :
    m9t06u_01ba_odBoxOk 4
      ⟨3331, 3459, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_150 :
    m9t06u_01ba_odBoxOk 4
      ⟨3459, 3587, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_151 :
    m9t06u_01ba_odBoxOk 4
      ⟨3587, 3715, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_152 :
    m9t06u_01ba_odBoxOk 4
      ⟨3715, 3843, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_153 :
    m9t06u_01ba_odBoxOk 4
      ⟨3843, 3971, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_154 :
    m9t06u_01ba_odBoxOk 4
      ⟨3971, 4099, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_155 :
    m9t06u_01ba_odBoxOk 4
      ⟨4099, 4227, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_156 :
    m9t06u_01ba_odBoxOk 4
      ⟨4227, 4355, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_157 :
    m9t06u_01ba_odBoxOk 4
      ⟨4355, 4483, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_158 :
    m9t06u_01ba_odBoxOk 4
      ⟨4483, 4611, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_159 :
    m9t06u_01ba_odBoxOk 4
      ⟨4611, 4739, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_160 :
    m9t06u_01ba_odBoxOk 4
      ⟨4739, 4867, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_161 :
    m9t06u_01ba_odBoxOk 4
      ⟨4867, 4995, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_162 :
    m9t06u_01ba_odBoxOk 4
      ⟨4995, 5123, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_163 :
    m9t06u_01ba_odBoxOk 4
      ⟨5123, 5379, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_164 :
    m9t06u_01ba_odBoxOk 4
      ⟨5379, 5635, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_165 :
    m9t06u_01ba_odBoxOk 4
      ⟨11270, 11779, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_166 :
    m9t06u_01ba_odBoxOk 4
      ⟨11779, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 4
      48 1
      1007 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 4
      48 1
      5 1 (m9t06u_01ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_59 <|
  hr
private theorem m9t06u_01ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 4
      48 1
      1635 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 4
      48 1
      1007 128 (m9t06u_01ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_119 <|
  hr
private theorem m9t06u_01ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 4
      48 1
      1635 128 m9t06u_01ba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od4_166 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06u_01ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 4
      48 1
      5 1 m9t06u_01ba_od4_boxes = true :=
  m9t06u_01ba_od4_ok_s0 <|
  m9t06u_01ba_od4_ok_s1 <|
  m9t06u_01ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
