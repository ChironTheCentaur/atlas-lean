/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA05bbCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.374844,1.375625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aba_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_05bb_od4_0 :
    m9aba_05bb_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_1 :
    m9aba_05bb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_2 :
    m9aba_05bb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_3 :
    m9aba_05bb_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_4 :
    m9aba_05bb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_5 :
    m9aba_05bb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_6 :
    m9aba_05bb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_7 :
    m9aba_05bb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_8 :
    m9aba_05bb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_9 :
    m9aba_05bb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_10 :
    m9aba_05bb_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_11 :
    m9aba_05bb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_12 :
    m9aba_05bb_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_13 :
    m9aba_05bb_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_14 :
    m9aba_05bb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_15 :
    m9aba_05bb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_16 :
    m9aba_05bb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_17 :
    m9aba_05bb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_18 :
    m9aba_05bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_19 :
    m9aba_05bb_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_20 :
    m9aba_05bb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_21 :
    m9aba_05bb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_22 :
    m9aba_05bb_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_23 :
    m9aba_05bb_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_24 :
    m9aba_05bb_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_25 :
    m9aba_05bb_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_26 :
    m9aba_05bb_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_27 :
    m9aba_05bb_odBoxOk 4
      ⟨779, 780, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_28 :
    m9aba_05bb_odBoxOk 4
      ⟨780, 781, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_29 :
    m9aba_05bb_odBoxOk 4
      ⟨1562, 1563, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_30 :
    m9aba_05bb_odBoxOk 4
      ⟨1563, 1564, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_31 :
    m9aba_05bb_odBoxOk 4
      ⟨1564, 1565, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_32 :
    m9aba_05bb_odBoxOk 4
      ⟨1565, 1566, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_33 :
    m9aba_05bb_odBoxOk 4
      ⟨783, 784, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_34 :
    m9aba_05bb_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_35 :
    m9aba_05bb_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_36 :
    m9aba_05bb_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_37 :
    m9aba_05bb_odBoxOk 4
      ⟨787, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_38 :
    m9aba_05bb_odBoxOk 4
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_39 :
    m9aba_05bb_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_40 :
    m9aba_05bb_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_41 :
    m9aba_05bb_odBoxOk 4
      ⟨795, 799, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_42 :
    m9aba_05bb_odBoxOk 4
      ⟨799, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_43 :
    m9aba_05bb_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_44 :
    m9aba_05bb_odBoxOk 4
      ⟨807, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_45 :
    m9aba_05bb_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_46 :
    m9aba_05bb_odBoxOk 4
      ⟨815, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_47 :
    m9aba_05bb_odBoxOk 4
      ⟨819, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_48 :
    m9aba_05bb_odBoxOk 4
      ⟨823, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_49 :
    m9aba_05bb_odBoxOk 4
      ⟨831, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_50 :
    m9aba_05bb_odBoxOk 4
      ⟨839, 847, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_51 :
    m9aba_05bb_odBoxOk 4
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_52 :
    m9aba_05bb_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_53 :
    m9aba_05bb_odBoxOk 4
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_54 :
    m9aba_05bb_odBoxOk 4
      ⟨871, 879, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_55 :
    m9aba_05bb_odBoxOk 4
      ⟨879, 887, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_56 :
    m9aba_05bb_odBoxOk 4
      ⟨887, 895, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_57 :
    m9aba_05bb_odBoxOk 4
      ⟨895, 903, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_58 :
    m9aba_05bb_odBoxOk 4
      ⟨903, 911, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_59 :
    m9aba_05bb_odBoxOk 4
      ⟨911, 919, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_60 :
    m9aba_05bb_odBoxOk 4
      ⟨919, 935, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_61 :
    m9aba_05bb_odBoxOk 4
      ⟨935, 951, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_62 :
    m9aba_05bb_odBoxOk 4
      ⟨951, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_63 :
    m9aba_05bb_odBoxOk 4
      ⟨967, 983, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_64 :
    m9aba_05bb_odBoxOk 4
      ⟨983, 999, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_65 :
    m9aba_05bb_odBoxOk 4
      ⟨999, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_66 :
    m9aba_05bb_odBoxOk 4
      ⟨1015, 1031, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_67 :
    m9aba_05bb_odBoxOk 4
      ⟨1031, 1047, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_68 :
    m9aba_05bb_odBoxOk 4
      ⟨1047, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_69 :
    m9aba_05bb_odBoxOk 4
      ⟨1063, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_70 :
    m9aba_05bb_odBoxOk 4
      ⟨1079, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_71 :
    m9aba_05bb_odBoxOk 4
      ⟨1095, 1111, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_72 :
    m9aba_05bb_odBoxOk 4
      ⟨1111, 1127, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_73 :
    m9aba_05bb_odBoxOk 4
      ⟨1127, 1143, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_74 :
    m9aba_05bb_odBoxOk 4
      ⟨1143, 1159, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_75 :
    m9aba_05bb_odBoxOk 4
      ⟨1159, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_76 :
    m9aba_05bb_odBoxOk 4
      ⟨1175, 1191, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_77 :
    m9aba_05bb_odBoxOk 4
      ⟨1191, 1207, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_78 :
    m9aba_05bb_odBoxOk 4
      ⟨1207, 1223, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_79 :
    m9aba_05bb_odBoxOk 4
      ⟨1223, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_80 :
    m9aba_05bb_odBoxOk 4
      ⟨1231, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_81 :
    m9aba_05bb_odBoxOk 4
      ⟨1239, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_82 :
    m9aba_05bb_odBoxOk 4
      ⟨1247, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_83 :
    m9aba_05bb_odBoxOk 4
      ⟨1255, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_84 :
    m9aba_05bb_odBoxOk 4
      ⟨1263, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_85 :
    m9aba_05bb_odBoxOk 4
      ⟨1271, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_86 :
    m9aba_05bb_odBoxOk 4
      ⟨1279, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_87 :
    m9aba_05bb_odBoxOk 4
      ⟨1287, 1295, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_88 :
    m9aba_05bb_odBoxOk 4
      ⟨1295, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_89 :
    m9aba_05bb_odBoxOk 4
      ⟨1303, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_90 :
    m9aba_05bb_odBoxOk 4
      ⟨1311, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_91 :
    m9aba_05bb_odBoxOk 4
      ⟨1319, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_92 :
    m9aba_05bb_odBoxOk 4
      ⟨1327, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_93 :
    m9aba_05bb_odBoxOk 4
      ⟨1335, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_94 :
    m9aba_05bb_odBoxOk 4
      ⟨1343, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_95 :
    m9aba_05bb_odBoxOk 4
      ⟨1351, 1359, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_96 :
    m9aba_05bb_odBoxOk 4
      ⟨1359, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_97 :
    m9aba_05bb_odBoxOk 4
      ⟨1367, 1375, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_98 :
    m9aba_05bb_odBoxOk 4
      ⟨1375, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_99 :
    m9aba_05bb_odBoxOk 4
      ⟨1383, 1391, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_100 :
    m9aba_05bb_odBoxOk 4
      ⟨1391, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_101 :
    m9aba_05bb_odBoxOk 4
      ⟨1399, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_102 :
    m9aba_05bb_odBoxOk 4
      ⟨1407, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_103 :
    m9aba_05bb_odBoxOk 4
      ⟨1415, 1423, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_104 :
    m9aba_05bb_odBoxOk 4
      ⟨1423, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_105 :
    m9aba_05bb_odBoxOk 4
      ⟨1431, 1439, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_106 :
    m9aba_05bb_odBoxOk 4
      ⟨1439, 1455, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_107 :
    m9aba_05bb_odBoxOk 4
      ⟨1455, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_108 :
    m9aba_05bb_odBoxOk 4
      ⟨1471, 1487, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_109 :
    m9aba_05bb_odBoxOk 4
      ⟨1487, 1503, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_110 :
    m9aba_05bb_odBoxOk 4
      ⟨1503, 1519, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_111 :
    m9aba_05bb_odBoxOk 4
      ⟨1519, 1535, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_112 :
    m9aba_05bb_odBoxOk 4
      ⟨1535, 1551, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_113 :
    m9aba_05bb_odBoxOk 4
      ⟨1551, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_114 :
    m9aba_05bb_odBoxOk 4
      ⟨1567, 1583, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_115 :
    m9aba_05bb_odBoxOk 4
      ⟨1583, 1599, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_116 :
    m9aba_05bb_odBoxOk 4
      ⟨1599, 1615, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_117 :
    m9aba_05bb_odBoxOk 4
      ⟨1615, 1631, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_118 :
    m9aba_05bb_odBoxOk 4
      ⟨1631, 1647, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_119 :
    m9aba_05bb_odBoxOk 4
      ⟨1647, 1663, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_120 :
    m9aba_05bb_odBoxOk 4
      ⟨1663, 1695, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_121 :
    m9aba_05bb_odBoxOk 4
      ⟨1695, 1727, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_122 :
    m9aba_05bb_odBoxOk 4
      ⟨1727, 1759, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_123 :
    m9aba_05bb_odBoxOk 4
      ⟨1759, 1791, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_124 :
    m9aba_05bb_odBoxOk 4
      ⟨1791, 1823, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_125 :
    m9aba_05bb_odBoxOk 4
      ⟨1823, 1855, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_126 :
    m9aba_05bb_odBoxOk 4
      ⟨1855, 1887, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_127 :
    m9aba_05bb_odBoxOk 4
      ⟨1887, 1919, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_128 :
    m9aba_05bb_odBoxOk 4
      ⟨1919, 1951, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_129 :
    m9aba_05bb_odBoxOk 4
      ⟨1951, 1983, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_130 :
    m9aba_05bb_odBoxOk 4
      ⟨1983, 2015, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_131 :
    m9aba_05bb_odBoxOk 4
      ⟨2015, 2047, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_132 :
    m9aba_05bb_odBoxOk 4
      ⟨2047, 2079, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_133 :
    m9aba_05bb_odBoxOk 4
      ⟨2079, 2111, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_134 :
    m9aba_05bb_odBoxOk 4
      ⟨2111, 2143, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_135 :
    m9aba_05bb_odBoxOk 4
      ⟨2143, 2207, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_136 :
    m9aba_05bb_odBoxOk 4
      ⟨2207, 2271, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_137 :
    m9aba_05bb_odBoxOk 4
      ⟨2271, 2335, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_138 :
    m9aba_05bb_odBoxOk 4
      ⟨2335, 2399, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_139 :
    m9aba_05bb_odBoxOk 4
      ⟨2399, 2463, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_140 :
    m9aba_05bb_odBoxOk 4
      ⟨2463, 2527, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_141 :
    m9aba_05bb_odBoxOk 4
      ⟨2527, 2591, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_142 :
    m9aba_05bb_odBoxOk 4
      ⟨2591, 2655, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_143 :
    m9aba_05bb_odBoxOk 4
      ⟨2655, 2719, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_144 :
    m9aba_05bb_odBoxOk 4
      ⟨2719, 2783, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_145 :
    m9aba_05bb_odBoxOk 4
      ⟨2783, 2847, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_146 :
    m9aba_05bb_odBoxOk 4
      ⟨2847, 2911, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_147 :
    m9aba_05bb_odBoxOk 4
      ⟨2911, 2975, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_148 :
    m9aba_05bb_odBoxOk 4
      ⟨2975, 3039, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_149 :
    m9aba_05bb_odBoxOk 4
      ⟨3039, 3103, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_150 :
    m9aba_05bb_odBoxOk 4
      ⟨3103, 3167, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_151 :
    m9aba_05bb_odBoxOk 4
      ⟨3167, 3295, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_152 :
    m9aba_05bb_odBoxOk 4
      ⟨3295, 3423, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_153 :
    m9aba_05bb_odBoxOk 4
      ⟨3423, 3551, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_154 :
    m9aba_05bb_odBoxOk 4
      ⟨3551, 3679, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_155 :
    m9aba_05bb_odBoxOk 4
      ⟨3679, 3807, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_156 :
    m9aba_05bb_odBoxOk 4
      ⟨3807, 3935, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_157 :
    m9aba_05bb_odBoxOk 4
      ⟨3935, 4063, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_158 :
    m9aba_05bb_odBoxOk 4
      ⟨4063, 4191, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_159 :
    m9aba_05bb_odBoxOk 4
      ⟨4191, 4319, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_160 :
    m9aba_05bb_odBoxOk 4
      ⟨4319, 4447, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_161 :
    m9aba_05bb_odBoxOk 4
      ⟨4447, 4575, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_162 :
    m9aba_05bb_odBoxOk 4
      ⟨4575, 4703, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_163 :
    m9aba_05bb_odBoxOk 4
      ⟨4703, 4831, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_164 :
    m9aba_05bb_odBoxOk 4
      ⟨4831, 4959, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_165 :
    m9aba_05bb_odBoxOk 4
      ⟨4959, 5087, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_166 :
    m9aba_05bb_odBoxOk 4
      ⟨5087, 5215, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_167 :
    m9aba_05bb_odBoxOk 4
      ⟨5215, 5471, 128, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_168 :
    m9aba_05bb_odBoxOk 4
      ⟨5471, 5727, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_169 :
    m9aba_05bb_odBoxOk 4
      ⟨11454, 11871, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_170 :
    m9aba_05bb_odBoxOk 4
      ⟨11871, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 4
      48 1
      919 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 4
      48 1
      5 1 (m9aba_05bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_59 <|
  hr
private theorem m9aba_05bb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 4
      48 1
      1663 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 4
      48 1
      919 128 (m9aba_05bb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_119 <|
  hr
private theorem m9aba_05bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 4
      48 1
      1663 128 m9aba_05bb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od4_170 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_05bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 4
      48 1
      5 1 m9aba_05bb_od4_boxes = true :=
  m9aba_05bb_od4_ok_s0 <|
  m9aba_05bb_od4_ok_s1 <|
  m9aba_05bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
