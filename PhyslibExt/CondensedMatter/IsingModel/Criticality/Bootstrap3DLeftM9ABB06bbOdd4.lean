/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06bbCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.382656,1.383438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9abb_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06bb_od4_0 :
    m9abb_06bb_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_1 :
    m9abb_06bb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_2 :
    m9abb_06bb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_3 :
    m9abb_06bb_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_4 :
    m9abb_06bb_odBoxOk 4
      ⟨85, 87, 16, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_5 :
    m9abb_06bb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_6 :
    m9abb_06bb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_7 :
    m9abb_06bb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_8 :
    m9abb_06bb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_9 :
    m9abb_06bb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_10 :
    m9abb_06bb_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_11 :
    m9abb_06bb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_12 :
    m9abb_06bb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_13 :
    m9abb_06bb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_14 :
    m9abb_06bb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_15 :
    m9abb_06bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_16 :
    m9abb_06bb_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_17 :
    m9abb_06bb_odBoxOk 4
      ⟨192, 193, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_18 :
    m9abb_06bb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_19 :
    m9abb_06bb_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_20 :
    m9abb_06bb_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_21 :
    m9abb_06bb_odBoxOk 4
      ⟨778, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_22 :
    m9abb_06bb_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_23 :
    m9abb_06bb_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_24 :
    m9abb_06bb_odBoxOk 4
      ⟨781, 782, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_25 :
    m9abb_06bb_odBoxOk 4
      ⟨782, 783, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_26 :
    m9abb_06bb_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_27 :
    m9abb_06bb_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_28 :
    m9abb_06bb_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_29 :
    m9abb_06bb_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_30 :
    m9abb_06bb_odBoxOk 4
      ⟨787, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_31 :
    m9abb_06bb_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_32 :
    m9abb_06bb_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_33 :
    m9abb_06bb_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_34 :
    m9abb_06bb_odBoxOk 4
      ⟨795, 799, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_35 :
    m9abb_06bb_odBoxOk 4
      ⟨799, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_36 :
    m9abb_06bb_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_37 :
    m9abb_06bb_odBoxOk 4
      ⟨807, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_38 :
    m9abb_06bb_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_39 :
    m9abb_06bb_odBoxOk 4
      ⟨815, 823, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_40 :
    m9abb_06bb_odBoxOk 4
      ⟨823, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_41 :
    m9abb_06bb_odBoxOk 4
      ⟨831, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_42 :
    m9abb_06bb_odBoxOk 4
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_43 :
    m9abb_06bb_odBoxOk 4
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_44 :
    m9abb_06bb_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_45 :
    m9abb_06bb_odBoxOk 4
      ⟨863, 871, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_46 :
    m9abb_06bb_odBoxOk 4
      ⟨871, 879, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_47 :
    m9abb_06bb_odBoxOk 4
      ⟨879, 887, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_48 :
    m9abb_06bb_odBoxOk 4
      ⟨887, 903, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_49 :
    m9abb_06bb_odBoxOk 4
      ⟨903, 919, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_50 :
    m9abb_06bb_odBoxOk 4
      ⟨919, 935, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_51 :
    m9abb_06bb_odBoxOk 4
      ⟨935, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_52 :
    m9abb_06bb_odBoxOk 4
      ⟨951, 967, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_53 :
    m9abb_06bb_odBoxOk 4
      ⟨967, 983, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_54 :
    m9abb_06bb_odBoxOk 4
      ⟨983, 999, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_55 :
    m9abb_06bb_odBoxOk 4
      ⟨999, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_56 :
    m9abb_06bb_odBoxOk 4
      ⟨1015, 1031, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_57 :
    m9abb_06bb_odBoxOk 4
      ⟨1031, 1047, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_58 :
    m9abb_06bb_odBoxOk 4
      ⟨1047, 1063, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_59 :
    m9abb_06bb_odBoxOk 4
      ⟨1063, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_60 :
    m9abb_06bb_odBoxOk 4
      ⟨1079, 1095, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_61 :
    m9abb_06bb_odBoxOk 4
      ⟨1095, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_62 :
    m9abb_06bb_odBoxOk 4
      ⟨1111, 1127, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_63 :
    m9abb_06bb_odBoxOk 4
      ⟨1127, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_64 :
    m9abb_06bb_odBoxOk 4
      ⟨1143, 1159, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_65 :
    m9abb_06bb_odBoxOk 4
      ⟨1159, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_66 :
    m9abb_06bb_odBoxOk 4
      ⟨1175, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_67 :
    m9abb_06bb_odBoxOk 4
      ⟨1191, 1207, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_68 :
    m9abb_06bb_odBoxOk 4
      ⟨1207, 1223, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_69 :
    m9abb_06bb_odBoxOk 4
      ⟨1223, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_70 :
    m9abb_06bb_odBoxOk 4
      ⟨1239, 1255, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_71 :
    m9abb_06bb_odBoxOk 4
      ⟨1255, 1271, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_72 :
    m9abb_06bb_odBoxOk 4
      ⟨1271, 1287, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_73 :
    m9abb_06bb_odBoxOk 4
      ⟨1287, 1303, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_74 :
    m9abb_06bb_odBoxOk 4
      ⟨1303, 1319, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_75 :
    m9abb_06bb_odBoxOk 4
      ⟨1319, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_76 :
    m9abb_06bb_odBoxOk 4
      ⟨1327, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_77 :
    m9abb_06bb_odBoxOk 4
      ⟨1335, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_78 :
    m9abb_06bb_odBoxOk 4
      ⟨1343, 1351, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_79 :
    m9abb_06bb_odBoxOk 4
      ⟨1351, 1359, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_80 :
    m9abb_06bb_odBoxOk 4
      ⟨1359, 1367, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_81 :
    m9abb_06bb_odBoxOk 4
      ⟨1367, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_82 :
    m9abb_06bb_odBoxOk 4
      ⟨1375, 1383, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_83 :
    m9abb_06bb_odBoxOk 4
      ⟨1383, 1391, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_84 :
    m9abb_06bb_odBoxOk 4
      ⟨1391, 1399, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_85 :
    m9abb_06bb_odBoxOk 4
      ⟨1399, 1407, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_86 :
    m9abb_06bb_odBoxOk 4
      ⟨1407, 1415, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_87 :
    m9abb_06bb_odBoxOk 4
      ⟨1415, 1423, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_88 :
    m9abb_06bb_odBoxOk 4
      ⟨1423, 1431, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_89 :
    m9abb_06bb_odBoxOk 4
      ⟨1431, 1439, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_90 :
    m9abb_06bb_odBoxOk 4
      ⟨1439, 1447, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_91 :
    m9abb_06bb_odBoxOk 4
      ⟨1447, 1455, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_92 :
    m9abb_06bb_odBoxOk 4
      ⟨1455, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_93 :
    m9abb_06bb_odBoxOk 4
      ⟨1463, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_94 :
    m9abb_06bb_odBoxOk 4
      ⟨1471, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_95 :
    m9abb_06bb_odBoxOk 4
      ⟨1479, 1487, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_96 :
    m9abb_06bb_odBoxOk 4
      ⟨1487, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_97 :
    m9abb_06bb_odBoxOk 4
      ⟨1495, 1503, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_98 :
    m9abb_06bb_odBoxOk 4
      ⟨1503, 1519, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_99 :
    m9abb_06bb_odBoxOk 4
      ⟨1519, 1535, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_100 :
    m9abb_06bb_odBoxOk 4
      ⟨1535, 1551, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_101 :
    m9abb_06bb_odBoxOk 4
      ⟨1551, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_102 :
    m9abb_06bb_odBoxOk 4
      ⟨1567, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_103 :
    m9abb_06bb_odBoxOk 4
      ⟨1583, 1599, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_104 :
    m9abb_06bb_odBoxOk 4
      ⟨1599, 1615, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_105 :
    m9abb_06bb_odBoxOk 4
      ⟨1615, 1631, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_106 :
    m9abb_06bb_odBoxOk 4
      ⟨1631, 1647, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_107 :
    m9abb_06bb_odBoxOk 4
      ⟨1647, 1663, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_108 :
    m9abb_06bb_odBoxOk 4
      ⟨1663, 1679, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_109 :
    m9abb_06bb_odBoxOk 4
      ⟨1679, 1711, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_110 :
    m9abb_06bb_odBoxOk 4
      ⟨1711, 1743, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_111 :
    m9abb_06bb_odBoxOk 4
      ⟨1743, 1775, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_112 :
    m9abb_06bb_odBoxOk 4
      ⟨1775, 1807, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_113 :
    m9abb_06bb_odBoxOk 4
      ⟨1807, 1839, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_114 :
    m9abb_06bb_odBoxOk 4
      ⟨1839, 1871, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_115 :
    m9abb_06bb_odBoxOk 4
      ⟨1871, 1903, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_116 :
    m9abb_06bb_odBoxOk 4
      ⟨1903, 1935, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_117 :
    m9abb_06bb_odBoxOk 4
      ⟨1935, 1967, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_118 :
    m9abb_06bb_odBoxOk 4
      ⟨1967, 1999, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_119 :
    m9abb_06bb_odBoxOk 4
      ⟨1999, 2031, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_120 :
    m9abb_06bb_odBoxOk 4
      ⟨2031, 2063, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_121 :
    m9abb_06bb_odBoxOk 4
      ⟨2063, 2127, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_122 :
    m9abb_06bb_odBoxOk 4
      ⟨2127, 2191, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_123 :
    m9abb_06bb_odBoxOk 4
      ⟨2191, 2255, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_124 :
    m9abb_06bb_odBoxOk 4
      ⟨2255, 2319, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_125 :
    m9abb_06bb_odBoxOk 4
      ⟨2319, 2383, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_126 :
    m9abb_06bb_odBoxOk 4
      ⟨2383, 2447, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_127 :
    m9abb_06bb_odBoxOk 4
      ⟨2447, 2511, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_128 :
    m9abb_06bb_odBoxOk 4
      ⟨2511, 2575, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_129 :
    m9abb_06bb_odBoxOk 4
      ⟨2575, 2639, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_130 :
    m9abb_06bb_odBoxOk 4
      ⟨2639, 2703, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_131 :
    m9abb_06bb_odBoxOk 4
      ⟨2703, 2767, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_132 :
    m9abb_06bb_odBoxOk 4
      ⟨2767, 2831, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_133 :
    m9abb_06bb_odBoxOk 4
      ⟨2831, 2895, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_134 :
    m9abb_06bb_odBoxOk 4
      ⟨2895, 3023, 128, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_135 :
    m9abb_06bb_odBoxOk 4
      ⟨3023, 3151, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_136 :
    m9abb_06bb_odBoxOk 4
      ⟨3151, 3279, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_137 :
    m9abb_06bb_odBoxOk 4
      ⟨3279, 3407, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_138 :
    m9abb_06bb_odBoxOk 4
      ⟨3407, 3535, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_139 :
    m9abb_06bb_odBoxOk 4
      ⟨3535, 3663, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_140 :
    m9abb_06bb_odBoxOk 4
      ⟨3663, 3791, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_141 :
    m9abb_06bb_odBoxOk 4
      ⟨3791, 3919, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_142 :
    m9abb_06bb_odBoxOk 4
      ⟨3919, 4047, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_143 :
    m9abb_06bb_odBoxOk 4
      ⟨4047, 4175, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_144 :
    m9abb_06bb_odBoxOk 4
      ⟨4175, 4303, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_145 :
    m9abb_06bb_odBoxOk 4
      ⟨4303, 4431, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_146 :
    m9abb_06bb_odBoxOk 4
      ⟨4431, 4559, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_147 :
    m9abb_06bb_odBoxOk 4
      ⟨4559, 4815, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_148 :
    m9abb_06bb_odBoxOk 4
      ⟨4815, 5071, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_149 :
    m9abb_06bb_odBoxOk 4
      ⟨5071, 5327, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_150 :
    m9abb_06bb_odBoxOk 4
      ⟨5327, 5583, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_151 :
    m9abb_06bb_odBoxOk 4
      ⟨5583, 5839, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_152 :
    m9abb_06bb_odBoxOk 4
      ⟨5839, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 4
      48 1
      1079 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 4
      48 1
      5 1 (m9abb_06bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_59 <|
  hr
private theorem m9abb_06bb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 4
      48 1
      2031 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 4
      48 1
      1079 128 (m9abb_06bb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_119 <|
  hr
private theorem m9abb_06bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 4
      48 1
      2031 128 m9abb_06bb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od4_152 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_06bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 4
      48 1
      5 1 m9abb_06bb_od4_boxes = true :=
  m9abb_06bb_od4_ok_s0 <|
  m9abb_06bb_od4_ok_s1 <|
  m9abb_06bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
