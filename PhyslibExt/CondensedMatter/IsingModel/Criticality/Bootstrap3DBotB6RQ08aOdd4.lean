/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ08aCore

/-!
# Mixed Odd Chunk 4 for `[0.51735,0.517525]x[1.3964,1.3966]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6rq_08a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_08a_od4_0 :
    b6rq_08a_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_1 :
    b6rq_08a_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_2 :
    b6rq_08a_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_3 :
    b6rq_08a_odBoxOk 4
      ⟨165, 169, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_4 :
    b6rq_08a_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_5 :
    b6rq_08a_odBoxOk 4
      ⟨173, 177, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_6 :
    b6rq_08a_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_7 :
    b6rq_08a_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_8 :
    b6rq_08a_odBoxOk 4
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_9 :
    b6rq_08a_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_10 :
    b6rq_08a_odBoxOk 4
      ⟨185, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_11 :
    b6rq_08a_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_12 :
    b6rq_08a_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_13 :
    b6rq_08a_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_14 :
    b6rq_08a_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_15 :
    b6rq_08a_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_16 :
    b6rq_08a_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_17 :
    b6rq_08a_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_18 :
    b6rq_08a_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_19 :
    b6rq_08a_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_20 :
    b6rq_08a_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_21 :
    b6rq_08a_odBoxOk 4
      ⟨390, 391, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_22 :
    b6rq_08a_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_23 :
    b6rq_08a_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_24 :
    b6rq_08a_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_25 :
    b6rq_08a_odBoxOk 4
      ⟨785, 786, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_26 :
    b6rq_08a_odBoxOk 4
      ⟨786, 787, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_27 :
    b6rq_08a_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_28 :
    b6rq_08a_odBoxOk 4
      ⟨788, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_29 :
    b6rq_08a_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_30 :
    b6rq_08a_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_31 :
    b6rq_08a_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_32 :
    b6rq_08a_odBoxOk 4
      ⟨795, 799, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_33 :
    b6rq_08a_odBoxOk 4
      ⟨799, 803, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_34 :
    b6rq_08a_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_35 :
    b6rq_08a_odBoxOk 4
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_36 :
    b6rq_08a_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_37 :
    b6rq_08a_odBoxOk 4
      ⟨815, 823, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_38 :
    b6rq_08a_odBoxOk 4
      ⟨823, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_39 :
    b6rq_08a_odBoxOk 4
      ⟨831, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_40 :
    b6rq_08a_odBoxOk 4
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_41 :
    b6rq_08a_odBoxOk 4
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_42 :
    b6rq_08a_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_43 :
    b6rq_08a_odBoxOk 4
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_44 :
    b6rq_08a_odBoxOk 4
      ⟨871, 879, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_45 :
    b6rq_08a_odBoxOk 4
      ⟨879, 895, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_46 :
    b6rq_08a_odBoxOk 4
      ⟨895, 911, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_47 :
    b6rq_08a_odBoxOk 4
      ⟨911, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_48 :
    b6rq_08a_odBoxOk 4
      ⟨927, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_49 :
    b6rq_08a_odBoxOk 4
      ⟨943, 959, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_50 :
    b6rq_08a_odBoxOk 4
      ⟨959, 975, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_51 :
    b6rq_08a_odBoxOk 4
      ⟨975, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_52 :
    b6rq_08a_odBoxOk 4
      ⟨991, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_53 :
    b6rq_08a_odBoxOk 4
      ⟨1007, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_54 :
    b6rq_08a_odBoxOk 4
      ⟨1023, 1039, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_55 :
    b6rq_08a_odBoxOk 4
      ⟨1039, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_56 :
    b6rq_08a_odBoxOk 4
      ⟨1055, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_57 :
    b6rq_08a_odBoxOk 4
      ⟨1071, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_58 :
    b6rq_08a_odBoxOk 4
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_59 :
    b6rq_08a_odBoxOk 4
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_60 :
    b6rq_08a_odBoxOk 4
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_61 :
    b6rq_08a_odBoxOk 4
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_62 :
    b6rq_08a_odBoxOk 4
      ⟨1151, 1167, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_63 :
    b6rq_08a_odBoxOk 4
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_64 :
    b6rq_08a_odBoxOk 4
      ⟨1183, 1199, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_65 :
    b6rq_08a_odBoxOk 4
      ⟨1199, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_66 :
    b6rq_08a_odBoxOk 4
      ⟨1215, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_67 :
    b6rq_08a_odBoxOk 4
      ⟨1231, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_68 :
    b6rq_08a_odBoxOk 4
      ⟨1247, 1263, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_69 :
    b6rq_08a_odBoxOk 4
      ⟨1263, 1279, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_70 :
    b6rq_08a_odBoxOk 4
      ⟨1279, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_71 :
    b6rq_08a_odBoxOk 4
      ⟨1287, 1295, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_72 :
    b6rq_08a_odBoxOk 4
      ⟨1295, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_73 :
    b6rq_08a_odBoxOk 4
      ⟨1303, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_74 :
    b6rq_08a_odBoxOk 4
      ⟨1311, 1319, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_75 :
    b6rq_08a_odBoxOk 4
      ⟨1319, 1327, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_76 :
    b6rq_08a_odBoxOk 4
      ⟨1327, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_77 :
    b6rq_08a_odBoxOk 4
      ⟨1335, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_78 :
    b6rq_08a_odBoxOk 4
      ⟨1343, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_79 :
    b6rq_08a_odBoxOk 4
      ⟨1351, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_80 :
    b6rq_08a_odBoxOk 4
      ⟨1359, 1367, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_81 :
    b6rq_08a_odBoxOk 4
      ⟨1367, 1375, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_82 :
    b6rq_08a_odBoxOk 4
      ⟨1375, 1383, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_83 :
    b6rq_08a_odBoxOk 4
      ⟨1383, 1387, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_84 :
    b6rq_08a_odBoxOk 4
      ⟨1387, 1391, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_85 :
    b6rq_08a_odBoxOk 4
      ⟨1391, 1395, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_86 :
    b6rq_08a_odBoxOk 4
      ⟨1395, 1399, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_87 :
    b6rq_08a_odBoxOk 4
      ⟨1399, 1403, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_88 :
    b6rq_08a_odBoxOk 4
      ⟨1403, 1407, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_89 :
    b6rq_08a_odBoxOk 4
      ⟨1407, 1411, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_90 :
    b6rq_08a_odBoxOk 4
      ⟨1411, 1415, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_91 :
    b6rq_08a_odBoxOk 4
      ⟨1415, 1419, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_92 :
    b6rq_08a_odBoxOk 4
      ⟨1419, 1423, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_93 :
    b6rq_08a_odBoxOk 4
      ⟨1423, 1427, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_94 :
    b6rq_08a_odBoxOk 4
      ⟨1427, 1431, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_95 :
    b6rq_08a_odBoxOk 4
      ⟨1431, 1439, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_96 :
    b6rq_08a_odBoxOk 4
      ⟨1439, 1447, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_97 :
    b6rq_08a_odBoxOk 4
      ⟨1447, 1455, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_98 :
    b6rq_08a_odBoxOk 4
      ⟨1455, 1463, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_99 :
    b6rq_08a_odBoxOk 4
      ⟨1463, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_100 :
    b6rq_08a_odBoxOk 4
      ⟨1471, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_101 :
    b6rq_08a_odBoxOk 4
      ⟨1479, 1487, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_102 :
    b6rq_08a_odBoxOk 4
      ⟨1487, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_103 :
    b6rq_08a_odBoxOk 4
      ⟨1495, 1503, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_104 :
    b6rq_08a_odBoxOk 4
      ⟨1503, 1519, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_105 :
    b6rq_08a_odBoxOk 4
      ⟨1519, 1535, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_106 :
    b6rq_08a_odBoxOk 4
      ⟨1535, 1551, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_107 :
    b6rq_08a_odBoxOk 4
      ⟨1551, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_108 :
    b6rq_08a_odBoxOk 4
      ⟨1567, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_109 :
    b6rq_08a_odBoxOk 4
      ⟨1583, 1599, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_110 :
    b6rq_08a_odBoxOk 4
      ⟨1599, 1615, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_111 :
    b6rq_08a_odBoxOk 4
      ⟨1615, 1631, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_112 :
    b6rq_08a_odBoxOk 4
      ⟨1631, 1647, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_113 :
    b6rq_08a_odBoxOk 4
      ⟨1647, 1663, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_114 :
    b6rq_08a_odBoxOk 4
      ⟨1663, 1679, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_115 :
    b6rq_08a_odBoxOk 4
      ⟨1679, 1711, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_116 :
    b6rq_08a_odBoxOk 4
      ⟨1711, 1743, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_117 :
    b6rq_08a_odBoxOk 4
      ⟨1743, 1775, 128, 35, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_118 :
    b6rq_08a_odBoxOk 4
      ⟨1775, 1807, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_119 :
    b6rq_08a_odBoxOk 4
      ⟨1807, 1839, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_120 :
    b6rq_08a_odBoxOk 4
      ⟨1839, 1871, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_121 :
    b6rq_08a_odBoxOk 4
      ⟨1871, 1903, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_122 :
    b6rq_08a_odBoxOk 4
      ⟨1903, 1935, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_123 :
    b6rq_08a_odBoxOk 4
      ⟨1935, 1967, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_124 :
    b6rq_08a_odBoxOk 4
      ⟨1967, 1999, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_125 :
    b6rq_08a_odBoxOk 4
      ⟨1999, 2031, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_126 :
    b6rq_08a_odBoxOk 4
      ⟨2031, 2063, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_127 :
    b6rq_08a_odBoxOk 4
      ⟨2063, 2127, 128, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_128 :
    b6rq_08a_odBoxOk 4
      ⟨2127, 2191, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_129 :
    b6rq_08a_odBoxOk 4
      ⟨2191, 2255, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_130 :
    b6rq_08a_odBoxOk 4
      ⟨2255, 2319, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_131 :
    b6rq_08a_odBoxOk 4
      ⟨2319, 2383, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_132 :
    b6rq_08a_odBoxOk 4
      ⟨2383, 2447, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_133 :
    b6rq_08a_odBoxOk 4
      ⟨2447, 2511, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_134 :
    b6rq_08a_odBoxOk 4
      ⟨2511, 2575, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_135 :
    b6rq_08a_odBoxOk 4
      ⟨2575, 2639, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_136 :
    b6rq_08a_odBoxOk 4
      ⟨2639, 2703, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_137 :
    b6rq_08a_odBoxOk 4
      ⟨2703, 2767, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_138 :
    b6rq_08a_odBoxOk 4
      ⟨2767, 2831, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_139 :
    b6rq_08a_odBoxOk 4
      ⟨2831, 2895, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_140 :
    b6rq_08a_odBoxOk 4
      ⟨2895, 2959, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_141 :
    b6rq_08a_odBoxOk 4
      ⟨2959, 3087, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_142 :
    b6rq_08a_odBoxOk 4
      ⟨3087, 3215, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_143 :
    b6rq_08a_odBoxOk 4
      ⟨3215, 3343, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_144 :
    b6rq_08a_odBoxOk 4
      ⟨3343, 3471, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_145 :
    b6rq_08a_odBoxOk 4
      ⟨3471, 3599, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_146 :
    b6rq_08a_odBoxOk 4
      ⟨3599, 3727, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_147 :
    b6rq_08a_odBoxOk 4
      ⟨3727, 3855, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_148 :
    b6rq_08a_odBoxOk 4
      ⟨3855, 3983, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_149 :
    b6rq_08a_odBoxOk 4
      ⟨3983, 4111, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_150 :
    b6rq_08a_odBoxOk 4
      ⟨4111, 4239, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_151 :
    b6rq_08a_odBoxOk 4
      ⟨4239, 4367, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_152 :
    b6rq_08a_odBoxOk 4
      ⟨4367, 4495, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_153 :
    b6rq_08a_odBoxOk 4
      ⟨4495, 4623, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_154 :
    b6rq_08a_odBoxOk 4
      ⟨4623, 4751, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_155 :
    b6rq_08a_odBoxOk 4
      ⟨4751, 4879, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_156 :
    b6rq_08a_odBoxOk 4
      ⟨4879, 5135, 128, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_157 :
    b6rq_08a_odBoxOk 4
      ⟨5135, 5391, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_158 :
    b6rq_08a_odBoxOk 4
      ⟨5391, 5647, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_159 :
    b6rq_08a_odBoxOk 4
      ⟨11294, 11791, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_160 :
    b6rq_08a_odBoxOk 4
      ⟨11791, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08a_pPos b6rq_08a_pNeg b6rq_08a_pPosCol b6rq_08a_pNegCol
      20694 20701 55856 55864 40000 4
      48 1
      1119 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08a_pPos b6rq_08a_pNeg b6rq_08a_pPosCol b6rq_08a_pNegCol
      20694 20701 55856 55864 40000 4
      48 1
      5 1 (b6rq_08a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_59 <|
  hr
private theorem b6rq_08a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08a_pPos b6rq_08a_pNeg b6rq_08a_pPosCol b6rq_08a_pNegCol
      20694 20701 55856 55864 40000 4
      48 1
      1839 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08a_pPos b6rq_08a_pNeg b6rq_08a_pPosCol b6rq_08a_pNegCol
      20694 20701 55856 55864 40000 4
      48 1
      1119 128 (b6rq_08a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_119 <|
  hr
private theorem b6rq_08a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08a_pPos b6rq_08a_pNeg b6rq_08a_pPosCol b6rq_08a_pNegCol
      20694 20701 55856 55864 40000 4
      48 1
      1839 128 b6rq_08a_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08a_od4_160 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_08a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08a_pPos b6rq_08a_pNeg b6rq_08a_pPosCol b6rq_08a_pNegCol
      20694 20701 55856 55864 40000 4
      48 1
      5 1 b6rq_08a_od4_boxes = true :=
  b6rq_08a_od4_ok_s0 <|
  b6rq_08a_od4_ok_s1 <|
  b6rq_08a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
