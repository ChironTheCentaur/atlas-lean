/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabaCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.517744]x[1.396875,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6sl_01aaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_01aaba_od4_0 :
    b6sl_01aaba_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_1 :
    b6sl_01aaba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_2 :
    b6sl_01aaba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_3 :
    b6sl_01aaba_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_4 :
    b6sl_01aaba_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_5 :
    b6sl_01aaba_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_6 :
    b6sl_01aaba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_7 :
    b6sl_01aaba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_8 :
    b6sl_01aaba_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_9 :
    b6sl_01aaba_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_10 :
    b6sl_01aaba_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_11 :
    b6sl_01aaba_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_12 :
    b6sl_01aaba_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_13 :
    b6sl_01aaba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_14 :
    b6sl_01aaba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_15 :
    b6sl_01aaba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_16 :
    b6sl_01aaba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_17 :
    b6sl_01aaba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_18 :
    b6sl_01aaba_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_19 :
    b6sl_01aaba_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_20 :
    b6sl_01aaba_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_21 :
    b6sl_01aaba_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_22 :
    b6sl_01aaba_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_23 :
    b6sl_01aaba_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_24 :
    b6sl_01aaba_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_25 :
    b6sl_01aaba_odBoxOk 4
      ⟨391, 392, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_26 :
    b6sl_01aaba_odBoxOk 4
      ⟨784, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_27 :
    b6sl_01aaba_odBoxOk 4
      ⟨785, 786, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_28 :
    b6sl_01aaba_odBoxOk 4
      ⟨786, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_29 :
    b6sl_01aaba_odBoxOk 4
      ⟨787, 789, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_30 :
    b6sl_01aaba_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_31 :
    b6sl_01aaba_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_32 :
    b6sl_01aaba_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_33 :
    b6sl_01aaba_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_34 :
    b6sl_01aaba_odBoxOk 4
      ⟨797, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_35 :
    b6sl_01aaba_odBoxOk 4
      ⟨799, 803, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_36 :
    b6sl_01aaba_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_37 :
    b6sl_01aaba_odBoxOk 4
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_38 :
    b6sl_01aaba_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_39 :
    b6sl_01aaba_odBoxOk 4
      ⟨815, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_40 :
    b6sl_01aaba_odBoxOk 4
      ⟨819, 823, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_41 :
    b6sl_01aaba_odBoxOk 4
      ⟨823, 831, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_42 :
    b6sl_01aaba_odBoxOk 4
      ⟨831, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_43 :
    b6sl_01aaba_odBoxOk 4
      ⟨839, 847, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_44 :
    b6sl_01aaba_odBoxOk 4
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_45 :
    b6sl_01aaba_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_46 :
    b6sl_01aaba_odBoxOk 4
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_47 :
    b6sl_01aaba_odBoxOk 4
      ⟨871, 879, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_48 :
    b6sl_01aaba_odBoxOk 4
      ⟨879, 887, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_49 :
    b6sl_01aaba_odBoxOk 4
      ⟨887, 895, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_50 :
    b6sl_01aaba_odBoxOk 4
      ⟨895, 903, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_51 :
    b6sl_01aaba_odBoxOk 4
      ⟨903, 911, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_52 :
    b6sl_01aaba_odBoxOk 4
      ⟨911, 919, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_53 :
    b6sl_01aaba_odBoxOk 4
      ⟨919, 935, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_54 :
    b6sl_01aaba_odBoxOk 4
      ⟨935, 951, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_55 :
    b6sl_01aaba_odBoxOk 4
      ⟨951, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_56 :
    b6sl_01aaba_odBoxOk 4
      ⟨967, 983, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_57 :
    b6sl_01aaba_odBoxOk 4
      ⟨983, 999, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_58 :
    b6sl_01aaba_odBoxOk 4
      ⟨999, 1015, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_59 :
    b6sl_01aaba_odBoxOk 4
      ⟨1015, 1031, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_60 :
    b6sl_01aaba_odBoxOk 4
      ⟨1031, 1047, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_61 :
    b6sl_01aaba_odBoxOk 4
      ⟨1047, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_62 :
    b6sl_01aaba_odBoxOk 4
      ⟨1063, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_63 :
    b6sl_01aaba_odBoxOk 4
      ⟨1079, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_64 :
    b6sl_01aaba_odBoxOk 4
      ⟨1095, 1111, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_65 :
    b6sl_01aaba_odBoxOk 4
      ⟨1111, 1127, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_66 :
    b6sl_01aaba_odBoxOk 4
      ⟨1127, 1143, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_67 :
    b6sl_01aaba_odBoxOk 4
      ⟨1143, 1159, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_68 :
    b6sl_01aaba_odBoxOk 4
      ⟨1159, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_69 :
    b6sl_01aaba_odBoxOk 4
      ⟨1175, 1191, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_70 :
    b6sl_01aaba_odBoxOk 4
      ⟨1191, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_71 :
    b6sl_01aaba_odBoxOk 4
      ⟨1199, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_72 :
    b6sl_01aaba_odBoxOk 4
      ⟨1207, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_73 :
    b6sl_01aaba_odBoxOk 4
      ⟨1215, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_74 :
    b6sl_01aaba_odBoxOk 4
      ⟨1223, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_75 :
    b6sl_01aaba_odBoxOk 4
      ⟨1231, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_76 :
    b6sl_01aaba_odBoxOk 4
      ⟨1239, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_77 :
    b6sl_01aaba_odBoxOk 4
      ⟨1247, 1255, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_78 :
    b6sl_01aaba_odBoxOk 4
      ⟨1255, 1263, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_79 :
    b6sl_01aaba_odBoxOk 4
      ⟨1263, 1271, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_80 :
    b6sl_01aaba_odBoxOk 4
      ⟨1271, 1279, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_81 :
    b6sl_01aaba_odBoxOk 4
      ⟨1279, 1287, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_82 :
    b6sl_01aaba_odBoxOk 4
      ⟨1287, 1295, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_83 :
    b6sl_01aaba_odBoxOk 4
      ⟨1295, 1303, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_84 :
    b6sl_01aaba_odBoxOk 4
      ⟨1303, 1311, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_85 :
    b6sl_01aaba_odBoxOk 4
      ⟨1311, 1319, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_86 :
    b6sl_01aaba_odBoxOk 4
      ⟨1319, 1327, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_87 :
    b6sl_01aaba_odBoxOk 4
      ⟨1327, 1335, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_88 :
    b6sl_01aaba_odBoxOk 4
      ⟨1335, 1343, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_89 :
    b6sl_01aaba_odBoxOk 4
      ⟨1343, 1351, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_90 :
    b6sl_01aaba_odBoxOk 4
      ⟨1351, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_91 :
    b6sl_01aaba_odBoxOk 4
      ⟨1359, 1367, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_92 :
    b6sl_01aaba_odBoxOk 4
      ⟨1367, 1375, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_93 :
    b6sl_01aaba_odBoxOk 4
      ⟨1375, 1383, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_94 :
    b6sl_01aaba_odBoxOk 4
      ⟨1383, 1391, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_95 :
    b6sl_01aaba_odBoxOk 4
      ⟨1391, 1399, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_96 :
    b6sl_01aaba_odBoxOk 4
      ⟨1399, 1407, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_97 :
    b6sl_01aaba_odBoxOk 4
      ⟨1407, 1415, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_98 :
    b6sl_01aaba_odBoxOk 4
      ⟨1415, 1423, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_99 :
    b6sl_01aaba_odBoxOk 4
      ⟨1423, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_100 :
    b6sl_01aaba_odBoxOk 4
      ⟨1431, 1439, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_101 :
    b6sl_01aaba_odBoxOk 4
      ⟨1439, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_102 :
    b6sl_01aaba_odBoxOk 4
      ⟨1447, 1463, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_103 :
    b6sl_01aaba_odBoxOk 4
      ⟨1463, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_104 :
    b6sl_01aaba_odBoxOk 4
      ⟨1479, 1495, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_105 :
    b6sl_01aaba_odBoxOk 4
      ⟨1495, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_106 :
    b6sl_01aaba_odBoxOk 4
      ⟨1511, 1527, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_107 :
    b6sl_01aaba_odBoxOk 4
      ⟨1527, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_108 :
    b6sl_01aaba_odBoxOk 4
      ⟨1543, 1559, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_109 :
    b6sl_01aaba_odBoxOk 4
      ⟨1559, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_110 :
    b6sl_01aaba_odBoxOk 4
      ⟨1575, 1591, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_111 :
    b6sl_01aaba_odBoxOk 4
      ⟨1591, 1607, 128, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_112 :
    b6sl_01aaba_odBoxOk 4
      ⟨1607, 1623, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_113 :
    b6sl_01aaba_odBoxOk 4
      ⟨1623, 1639, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_114 :
    b6sl_01aaba_odBoxOk 4
      ⟨1639, 1671, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_115 :
    b6sl_01aaba_odBoxOk 4
      ⟨1671, 1703, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_116 :
    b6sl_01aaba_odBoxOk 4
      ⟨1703, 1735, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_117 :
    b6sl_01aaba_odBoxOk 4
      ⟨1735, 1767, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_118 :
    b6sl_01aaba_odBoxOk 4
      ⟨1767, 1799, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_119 :
    b6sl_01aaba_odBoxOk 4
      ⟨1799, 1831, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_120 :
    b6sl_01aaba_odBoxOk 4
      ⟨1831, 1863, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_121 :
    b6sl_01aaba_odBoxOk 4
      ⟨1863, 1895, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_122 :
    b6sl_01aaba_odBoxOk 4
      ⟨1895, 1927, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_123 :
    b6sl_01aaba_odBoxOk 4
      ⟨1927, 1959, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_124 :
    b6sl_01aaba_odBoxOk 4
      ⟨1959, 1991, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_125 :
    b6sl_01aaba_odBoxOk 4
      ⟨1991, 2023, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_126 :
    b6sl_01aaba_odBoxOk 4
      ⟨2023, 2055, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_127 :
    b6sl_01aaba_odBoxOk 4
      ⟨2055, 2119, 128, 32, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_128 :
    b6sl_01aaba_odBoxOk 4
      ⟨2119, 2183, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_129 :
    b6sl_01aaba_odBoxOk 4
      ⟨2183, 2247, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_130 :
    b6sl_01aaba_odBoxOk 4
      ⟨2247, 2311, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_131 :
    b6sl_01aaba_odBoxOk 4
      ⟨2311, 2375, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_132 :
    b6sl_01aaba_odBoxOk 4
      ⟨2375, 2439, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_133 :
    b6sl_01aaba_odBoxOk 4
      ⟨2439, 2503, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_134 :
    b6sl_01aaba_odBoxOk 4
      ⟨2503, 2567, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_135 :
    b6sl_01aaba_odBoxOk 4
      ⟨2567, 2631, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_136 :
    b6sl_01aaba_odBoxOk 4
      ⟨2631, 2695, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_137 :
    b6sl_01aaba_odBoxOk 4
      ⟨2695, 2759, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_138 :
    b6sl_01aaba_odBoxOk 4
      ⟨2759, 2823, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_139 :
    b6sl_01aaba_odBoxOk 4
      ⟨2823, 2887, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_140 :
    b6sl_01aaba_odBoxOk 4
      ⟨2887, 2951, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_141 :
    b6sl_01aaba_odBoxOk 4
      ⟨2951, 3079, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_142 :
    b6sl_01aaba_odBoxOk 4
      ⟨3079, 3207, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_143 :
    b6sl_01aaba_odBoxOk 4
      ⟨3207, 3335, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_144 :
    b6sl_01aaba_odBoxOk 4
      ⟨3335, 3463, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_145 :
    b6sl_01aaba_odBoxOk 4
      ⟨3463, 3591, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_146 :
    b6sl_01aaba_odBoxOk 4
      ⟨3591, 3719, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_147 :
    b6sl_01aaba_odBoxOk 4
      ⟨3719, 3847, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_148 :
    b6sl_01aaba_odBoxOk 4
      ⟨3847, 3975, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_149 :
    b6sl_01aaba_odBoxOk 4
      ⟨3975, 4103, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_150 :
    b6sl_01aaba_odBoxOk 4
      ⟨4103, 4231, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_151 :
    b6sl_01aaba_odBoxOk 4
      ⟨4231, 4359, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_152 :
    b6sl_01aaba_odBoxOk 4
      ⟨4359, 4487, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_153 :
    b6sl_01aaba_odBoxOk 4
      ⟨4487, 4615, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_154 :
    b6sl_01aaba_odBoxOk 4
      ⟨4615, 4743, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_155 :
    b6sl_01aaba_odBoxOk 4
      ⟨4743, 4871, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_156 :
    b6sl_01aaba_odBoxOk 4
      ⟨4871, 5127, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_157 :
    b6sl_01aaba_odBoxOk 4
      ⟨5127, 5383, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_158 :
    b6sl_01aaba_odBoxOk 4
      ⟨5383, 5639, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_159 :
    b6sl_01aaba_odBoxOk 4
      ⟨11278, 11783, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_160 :
    b6sl_01aaba_odBoxOk 4
      ⟨11783, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 4
      48 1
      1031 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 4
      48 1
      5 1 (b6sl_01aaba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_59 <|
  hr
private theorem b6sl_01aaba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 4
      48 1
      1831 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 4
      48 1
      1031 128 (b6sl_01aaba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_119 <|
  hr
private theorem b6sl_01aaba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 4
      48 1
      1831 128 b6sl_01aaba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od4_160 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_01aaba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 4
      48 1
      5 1 b6sl_01aaba_od4_boxes = true :=
  b6sl_01aaba_od4_ok_s0 <|
  b6sl_01aaba_od4_ok_s1 <|
  b6sl_01aaba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
