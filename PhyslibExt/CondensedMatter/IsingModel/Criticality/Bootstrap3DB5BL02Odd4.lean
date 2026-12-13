/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL02Core

/-!
# Mixed Odd Chunk 4 for `[0.517,0.5177]x[1.385375,1.386313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5bl_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_02_od4_0 :
    b5bl_02_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_1 :
    b5bl_02_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_2 :
    b5bl_02_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_3 :
    b5bl_02_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_4 :
    b5bl_02_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_5 :
    b5bl_02_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_6 :
    b5bl_02_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_7 :
    b5bl_02_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_8 :
    b5bl_02_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_9 :
    b5bl_02_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_10 :
    b5bl_02_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_11 :
    b5bl_02_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_12 :
    b5bl_02_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_13 :
    b5bl_02_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_14 :
    b5bl_02_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_15 :
    b5bl_02_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_16 :
    b5bl_02_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_17 :
    b5bl_02_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_18 :
    b5bl_02_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_19 :
    b5bl_02_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_20 :
    b5bl_02_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_21 :
    b5bl_02_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_22 :
    b5bl_02_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_23 :
    b5bl_02_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_24 :
    b5bl_02_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_25 :
    b5bl_02_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_26 :
    b5bl_02_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_27 :
    b5bl_02_odBoxOk 4
      ⟨391, 392, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_28 :
    b5bl_02_odBoxOk 4
      ⟨784, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_29 :
    b5bl_02_odBoxOk 4
      ⟨785, 787, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_30 :
    b5bl_02_odBoxOk 4
      ⟨787, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_31 :
    b5bl_02_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_32 :
    b5bl_02_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_33 :
    b5bl_02_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_34 :
    b5bl_02_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_35 :
    b5bl_02_odBoxOk 4
      ⟨797, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_36 :
    b5bl_02_odBoxOk 4
      ⟨799, 803, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_37 :
    b5bl_02_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_38 :
    b5bl_02_odBoxOk 4
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_39 :
    b5bl_02_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_40 :
    b5bl_02_odBoxOk 4
      ⟨815, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_41 :
    b5bl_02_odBoxOk 4
      ⟨819, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_42 :
    b5bl_02_odBoxOk 4
      ⟨823, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_43 :
    b5bl_02_odBoxOk 4
      ⟨827, 831, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_44 :
    b5bl_02_odBoxOk 4
      ⟨831, 839, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_45 :
    b5bl_02_odBoxOk 4
      ⟨839, 847, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_46 :
    b5bl_02_odBoxOk 4
      ⟨847, 855, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_47 :
    b5bl_02_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_48 :
    b5bl_02_odBoxOk 4
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_49 :
    b5bl_02_odBoxOk 4
      ⟨871, 879, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_50 :
    b5bl_02_odBoxOk 4
      ⟨879, 887, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_51 :
    b5bl_02_odBoxOk 4
      ⟨887, 895, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_52 :
    b5bl_02_odBoxOk 4
      ⟨895, 903, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_53 :
    b5bl_02_odBoxOk 4
      ⟨903, 911, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_54 :
    b5bl_02_odBoxOk 4
      ⟨911, 919, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_55 :
    b5bl_02_odBoxOk 4
      ⟨919, 927, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_56 :
    b5bl_02_odBoxOk 4
      ⟨927, 935, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_57 :
    b5bl_02_odBoxOk 4
      ⟨935, 943, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_58 :
    b5bl_02_odBoxOk 4
      ⟨943, 951, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_59 :
    b5bl_02_odBoxOk 4
      ⟨951, 959, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_60 :
    b5bl_02_odBoxOk 4
      ⟨959, 967, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_61 :
    b5bl_02_odBoxOk 4
      ⟨967, 975, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_62 :
    b5bl_02_odBoxOk 4
      ⟨975, 983, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_63 :
    b5bl_02_odBoxOk 4
      ⟨983, 991, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_64 :
    b5bl_02_odBoxOk 4
      ⟨991, 999, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_65 :
    b5bl_02_odBoxOk 4
      ⟨999, 1007, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_66 :
    b5bl_02_odBoxOk 4
      ⟨1007, 1023, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_67 :
    b5bl_02_odBoxOk 4
      ⟨1023, 1039, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_68 :
    b5bl_02_odBoxOk 4
      ⟨1039, 1055, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_69 :
    b5bl_02_odBoxOk 4
      ⟨1055, 1071, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_70 :
    b5bl_02_odBoxOk 4
      ⟨1071, 1087, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_71 :
    b5bl_02_odBoxOk 4
      ⟨1087, 1103, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_72 :
    b5bl_02_odBoxOk 4
      ⟨1103, 1119, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_73 :
    b5bl_02_odBoxOk 4
      ⟨1119, 1135, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_74 :
    b5bl_02_odBoxOk 4
      ⟨1135, 1151, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_75 :
    b5bl_02_odBoxOk 4
      ⟨1151, 1159, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_76 :
    b5bl_02_odBoxOk 4
      ⟨1159, 1167, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_77 :
    b5bl_02_odBoxOk 4
      ⟨1167, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_78 :
    b5bl_02_odBoxOk 4
      ⟨1175, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_79 :
    b5bl_02_odBoxOk 4
      ⟨1183, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_80 :
    b5bl_02_odBoxOk 4
      ⟨1191, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_81 :
    b5bl_02_odBoxOk 4
      ⟨1199, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_82 :
    b5bl_02_odBoxOk 4
      ⟨1207, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_83 :
    b5bl_02_odBoxOk 4
      ⟨1215, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_84 :
    b5bl_02_odBoxOk 4
      ⟨1223, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_85 :
    b5bl_02_odBoxOk 4
      ⟨1231, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_86 :
    b5bl_02_odBoxOk 4
      ⟨1239, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_87 :
    b5bl_02_odBoxOk 4
      ⟨1247, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_88 :
    b5bl_02_odBoxOk 4
      ⟨1255, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_89 :
    b5bl_02_odBoxOk 4
      ⟨1263, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_90 :
    b5bl_02_odBoxOk 4
      ⟨1271, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_91 :
    b5bl_02_odBoxOk 4
      ⟨1279, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_92 :
    b5bl_02_odBoxOk 4
      ⟨1287, 1295, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_93 :
    b5bl_02_odBoxOk 4
      ⟨1295, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_94 :
    b5bl_02_odBoxOk 4
      ⟨1303, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_95 :
    b5bl_02_odBoxOk 4
      ⟨1311, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_96 :
    b5bl_02_odBoxOk 4
      ⟨1319, 1335, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_97 :
    b5bl_02_odBoxOk 4
      ⟨1335, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_98 :
    b5bl_02_odBoxOk 4
      ⟨1351, 1367, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_99 :
    b5bl_02_odBoxOk 4
      ⟨1367, 1383, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_100 :
    b5bl_02_odBoxOk 4
      ⟨1383, 1399, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_101 :
    b5bl_02_odBoxOk 4
      ⟨1399, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_102 :
    b5bl_02_odBoxOk 4
      ⟨1415, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_103 :
    b5bl_02_odBoxOk 4
      ⟨1431, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_104 :
    b5bl_02_odBoxOk 4
      ⟨1447, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_105 :
    b5bl_02_odBoxOk 4
      ⟨1463, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_106 :
    b5bl_02_odBoxOk 4
      ⟨1479, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_107 :
    b5bl_02_odBoxOk 4
      ⟨1495, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_108 :
    b5bl_02_odBoxOk 4
      ⟨1511, 1527, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_109 :
    b5bl_02_odBoxOk 4
      ⟨1527, 1543, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_110 :
    b5bl_02_odBoxOk 4
      ⟨1543, 1559, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_111 :
    b5bl_02_odBoxOk 4
      ⟨1559, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_112 :
    b5bl_02_odBoxOk 4
      ⟨1575, 1591, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_113 :
    b5bl_02_odBoxOk 4
      ⟨1591, 1607, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_114 :
    b5bl_02_odBoxOk 4
      ⟨1607, 1623, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_115 :
    b5bl_02_odBoxOk 4
      ⟨1623, 1639, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_116 :
    b5bl_02_odBoxOk 4
      ⟨1639, 1655, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_117 :
    b5bl_02_odBoxOk 4
      ⟨1655, 1687, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_118 :
    b5bl_02_odBoxOk 4
      ⟨1687, 1719, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_119 :
    b5bl_02_odBoxOk 4
      ⟨1719, 1751, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_120 :
    b5bl_02_odBoxOk 4
      ⟨1751, 1783, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_121 :
    b5bl_02_odBoxOk 4
      ⟨1783, 1815, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_122 :
    b5bl_02_odBoxOk 4
      ⟨1815, 1847, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_123 :
    b5bl_02_odBoxOk 4
      ⟨1847, 1879, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_124 :
    b5bl_02_odBoxOk 4
      ⟨1879, 1911, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_125 :
    b5bl_02_odBoxOk 4
      ⟨1911, 1943, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_126 :
    b5bl_02_odBoxOk 4
      ⟨1943, 1975, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_127 :
    b5bl_02_odBoxOk 4
      ⟨1975, 2007, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_128 :
    b5bl_02_odBoxOk 4
      ⟨2007, 2039, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_129 :
    b5bl_02_odBoxOk 4
      ⟨2039, 2071, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_130 :
    b5bl_02_odBoxOk 4
      ⟨2071, 2103, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_131 :
    b5bl_02_odBoxOk 4
      ⟨2103, 2135, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_132 :
    b5bl_02_odBoxOk 4
      ⟨2135, 2167, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_133 :
    b5bl_02_odBoxOk 4
      ⟨2167, 2199, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_134 :
    b5bl_02_odBoxOk 4
      ⟨2199, 2263, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_135 :
    b5bl_02_odBoxOk 4
      ⟨2263, 2327, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_136 :
    b5bl_02_odBoxOk 4
      ⟨2327, 2391, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_137 :
    b5bl_02_odBoxOk 4
      ⟨2391, 2455, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_138 :
    b5bl_02_odBoxOk 4
      ⟨2455, 2519, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_139 :
    b5bl_02_odBoxOk 4
      ⟨2519, 2583, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_140 :
    b5bl_02_odBoxOk 4
      ⟨2583, 2647, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_141 :
    b5bl_02_odBoxOk 4
      ⟨2647, 2711, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_142 :
    b5bl_02_odBoxOk 4
      ⟨2711, 2775, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_143 :
    b5bl_02_odBoxOk 4
      ⟨2775, 2839, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_144 :
    b5bl_02_odBoxOk 4
      ⟨2839, 2903, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_145 :
    b5bl_02_odBoxOk 4
      ⟨2903, 2967, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_146 :
    b5bl_02_odBoxOk 4
      ⟨2967, 3031, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_147 :
    b5bl_02_odBoxOk 4
      ⟨3031, 3095, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_148 :
    b5bl_02_odBoxOk 4
      ⟨3095, 3159, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_149 :
    b5bl_02_odBoxOk 4
      ⟨3159, 3223, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_150 :
    b5bl_02_odBoxOk 4
      ⟨3223, 3287, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_151 :
    b5bl_02_odBoxOk 4
      ⟨3287, 3351, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_152 :
    b5bl_02_odBoxOk 4
      ⟨3351, 3479, 128, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_153 :
    b5bl_02_odBoxOk 4
      ⟨3479, 3607, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_154 :
    b5bl_02_odBoxOk 4
      ⟨3607, 3735, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_155 :
    b5bl_02_odBoxOk 4
      ⟨3735, 3863, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_156 :
    b5bl_02_odBoxOk 4
      ⟨3863, 3991, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_157 :
    b5bl_02_odBoxOk 4
      ⟨3991, 4119, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_158 :
    b5bl_02_odBoxOk 4
      ⟨4119, 4247, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_159 :
    b5bl_02_odBoxOk 4
      ⟨4247, 4375, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_160 :
    b5bl_02_odBoxOk 4
      ⟨4375, 4503, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_161 :
    b5bl_02_odBoxOk 4
      ⟨4503, 4631, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_162 :
    b5bl_02_odBoxOk 4
      ⟨4631, 4759, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_163 :
    b5bl_02_odBoxOk 4
      ⟨4759, 4887, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_164 :
    b5bl_02_odBoxOk 4
      ⟨4887, 5015, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_165 :
    b5bl_02_odBoxOk 4
      ⟨5015, 5143, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_166 :
    b5bl_02_odBoxOk 4
      ⟨5143, 5271, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_167 :
    b5bl_02_odBoxOk 4
      ⟨5271, 5399, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_168 :
    b5bl_02_odBoxOk 4
      ⟨5399, 5527, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_169 :
    b5bl_02_odBoxOk 4
      ⟨5527, 5783, 128, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_170 :
    b5bl_02_odBoxOk 4
      ⟨11566, 11927, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_171 :
    b5bl_02_odBoxOk 4
      ⟨11927, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 4
      48 1
      959 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 4
      48 1
      5 1 (b5bl_02_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_59 <|
  hr
private theorem b5bl_02_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 4
      48 1
      1751 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 4
      48 1
      959 128 (b5bl_02_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_119 <|
  hr
private theorem b5bl_02_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 4
      48 1
      1751 128 b5bl_02_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od4_171 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_02_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 4
      48 1
      5 1 b5bl_02_od4_boxes = true :=
  b5bl_02_od4_ok_s0 <|
  b5bl_02_od4_ok_s1 <|
  b5bl_02_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
