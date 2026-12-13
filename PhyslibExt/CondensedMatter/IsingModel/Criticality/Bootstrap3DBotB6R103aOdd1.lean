/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103aCore

/-!
# Mixed Odd Chunk 1 for `[0.5177,0.51805]x[1.397,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6r1_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03a_od1_0 :
    b6r1_03a_odBoxOk 1
      ⟨256, 257, 128, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_1 :
    b6r1_03a_odBoxOk 1
      ⟨257, 259, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_2 :
    b6r1_03a_odBoxOk 1
      ⟨259, 263, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_3 :
    b6r1_03a_odBoxOk 1
      ⟨263, 271, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_4 :
    b6r1_03a_odBoxOk 1
      ⟨271, 287, 128, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_5 :
    b6r1_03a_odBoxOk 1
      ⟨287, 303, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_6 :
    b6r1_03a_odBoxOk 1
      ⟨303, 319, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_7 :
    b6r1_03a_odBoxOk 1
      ⟨319, 335, 128, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_8 :
    b6r1_03a_odBoxOk 1
      ⟨335, 351, 128, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_9 :
    b6r1_03a_odBoxOk 1
      ⟨351, 367, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_10 :
    b6r1_03a_odBoxOk 1
      ⟨367, 383, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_11 :
    b6r1_03a_odBoxOk 1
      ⟨383, 399, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_12 :
    b6r1_03a_odBoxOk 1
      ⟨399, 415, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_13 :
    b6r1_03a_odBoxOk 1
      ⟨415, 431, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_14 :
    b6r1_03a_odBoxOk 1
      ⟨431, 447, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_15 :
    b6r1_03a_odBoxOk 1
      ⟨447, 463, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_16 :
    b6r1_03a_odBoxOk 1
      ⟨463, 479, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_17 :
    b6r1_03a_odBoxOk 1
      ⟨479, 495, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_18 :
    b6r1_03a_odBoxOk 1
      ⟨495, 511, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_19 :
    b6r1_03a_odBoxOk 1
      ⟨511, 527, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_20 :
    b6r1_03a_odBoxOk 1
      ⟨527, 543, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_21 :
    b6r1_03a_odBoxOk 1
      ⟨543, 559, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_22 :
    b6r1_03a_odBoxOk 1
      ⟨559, 575, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_23 :
    b6r1_03a_odBoxOk 1
      ⟨575, 591, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_24 :
    b6r1_03a_odBoxOk 1
      ⟨591, 607, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_25 :
    b6r1_03a_odBoxOk 1
      ⟨607, 623, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_26 :
    b6r1_03a_odBoxOk 1
      ⟨623, 639, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_27 :
    b6r1_03a_odBoxOk 1
      ⟨639, 655, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_28 :
    b6r1_03a_odBoxOk 1
      ⟨655, 671, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_29 :
    b6r1_03a_odBoxOk 1
      ⟨671, 687, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_30 :
    b6r1_03a_odBoxOk 1
      ⟨687, 703, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_31 :
    b6r1_03a_odBoxOk 1
      ⟨703, 719, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_32 :
    b6r1_03a_odBoxOk 1
      ⟨719, 735, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_33 :
    b6r1_03a_odBoxOk 1
      ⟨735, 751, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_34 :
    b6r1_03a_odBoxOk 1
      ⟨751, 767, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_35 :
    b6r1_03a_odBoxOk 1
      ⟨767, 783, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_36 :
    b6r1_03a_odBoxOk 1
      ⟨783, 799, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_37 :
    b6r1_03a_odBoxOk 1
      ⟨799, 815, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_38 :
    b6r1_03a_odBoxOk 1
      ⟨815, 831, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_39 :
    b6r1_03a_odBoxOk 1
      ⟨831, 847, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_40 :
    b6r1_03a_odBoxOk 1
      ⟨847, 863, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_41 :
    b6r1_03a_odBoxOk 1
      ⟨863, 879, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_42 :
    b6r1_03a_odBoxOk 1
      ⟨879, 895, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_43 :
    b6r1_03a_odBoxOk 1
      ⟨895, 911, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_44 :
    b6r1_03a_odBoxOk 1
      ⟨911, 927, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_45 :
    b6r1_03a_odBoxOk 1
      ⟨927, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_46 :
    b6r1_03a_odBoxOk 1
      ⟨943, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_47 :
    b6r1_03a_odBoxOk 1
      ⟨959, 975, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_48 :
    b6r1_03a_odBoxOk 1
      ⟨975, 991, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_49 :
    b6r1_03a_odBoxOk 1
      ⟨991, 1007, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_50 :
    b6r1_03a_odBoxOk 1
      ⟨1007, 1023, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_51 :
    b6r1_03a_odBoxOk 1
      ⟨1023, 1031, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_52 :
    b6r1_03a_odBoxOk 1
      ⟨1031, 1039, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_53 :
    b6r1_03a_odBoxOk 1
      ⟨1039, 1047, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_54 :
    b6r1_03a_odBoxOk 1
      ⟨1047, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_55 :
    b6r1_03a_odBoxOk 1
      ⟨1055, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_56 :
    b6r1_03a_odBoxOk 1
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_57 :
    b6r1_03a_odBoxOk 1
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_58 :
    b6r1_03a_odBoxOk 1
      ⟨1079, 1087, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_59 :
    b6r1_03a_odBoxOk 1
      ⟨1087, 1095, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_60 :
    b6r1_03a_odBoxOk 1
      ⟨1095, 1103, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_61 :
    b6r1_03a_odBoxOk 1
      ⟨1103, 1111, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_62 :
    b6r1_03a_odBoxOk 1
      ⟨1111, 1119, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_63 :
    b6r1_03a_odBoxOk 1
      ⟨1119, 1127, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_64 :
    b6r1_03a_odBoxOk 1
      ⟨1127, 1135, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_65 :
    b6r1_03a_odBoxOk 1
      ⟨1135, 1139, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_66 :
    b6r1_03a_odBoxOk 1
      ⟨1139, 1143, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_67 :
    b6r1_03a_odBoxOk 1
      ⟨1143, 1147, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_68 :
    b6r1_03a_odBoxOk 1
      ⟨1147, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_69 :
    b6r1_03a_odBoxOk 1
      ⟨1151, 1155, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_70 :
    b6r1_03a_odBoxOk 1
      ⟨1155, 1159, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_71 :
    b6r1_03a_odBoxOk 1
      ⟨1159, 1163, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_72 :
    b6r1_03a_odBoxOk 1
      ⟨1163, 1167, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_73 :
    b6r1_03a_odBoxOk 1
      ⟨1167, 1171, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_74 :
    b6r1_03a_odBoxOk 1
      ⟨1171, 1175, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_75 :
    b6r1_03a_odBoxOk 1
      ⟨1175, 1179, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_76 :
    b6r1_03a_odBoxOk 1
      ⟨1179, 1183, 128, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_77 :
    b6r1_03a_odBoxOk 1
      ⟨1183, 1185, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_78 :
    b6r1_03a_odBoxOk 1
      ⟨1185, 1187, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_79 :
    b6r1_03a_odBoxOk 1
      ⟨1187, 1189, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_80 :
    b6r1_03a_odBoxOk 1
      ⟨1189, 1191, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_81 :
    b6r1_03a_odBoxOk 1
      ⟨1191, 1193, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_82 :
    b6r1_03a_odBoxOk 1
      ⟨1193, 1195, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_83 :
    b6r1_03a_odBoxOk 1
      ⟨1195, 1199, 128, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_84 :
    b6r1_03a_odBoxOk 1
      ⟨1199, 1203, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_85 :
    b6r1_03a_odBoxOk 1
      ⟨1203, 1207, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_86 :
    b6r1_03a_odBoxOk 1
      ⟨1207, 1211, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_87 :
    b6r1_03a_odBoxOk 1
      ⟨1211, 1215, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_88 :
    b6r1_03a_odBoxOk 1
      ⟨1215, 1219, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_89 :
    b6r1_03a_odBoxOk 1
      ⟨1219, 1223, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_90 :
    b6r1_03a_odBoxOk 1
      ⟨1223, 1227, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_91 :
    b6r1_03a_odBoxOk 1
      ⟨1227, 1231, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_92 :
    b6r1_03a_odBoxOk 1
      ⟨1231, 1235, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_93 :
    b6r1_03a_odBoxOk 1
      ⟨1235, 1239, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_94 :
    b6r1_03a_odBoxOk 1
      ⟨1239, 1247, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_95 :
    b6r1_03a_odBoxOk 1
      ⟨1247, 1255, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_96 :
    b6r1_03a_odBoxOk 1
      ⟨1255, 1263, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_97 :
    b6r1_03a_odBoxOk 1
      ⟨1263, 1271, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_98 :
    b6r1_03a_odBoxOk 1
      ⟨1271, 1279, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_99 :
    b6r1_03a_odBoxOk 1
      ⟨1279, 1287, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_100 :
    b6r1_03a_odBoxOk 1
      ⟨1287, 1295, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_101 :
    b6r1_03a_odBoxOk 1
      ⟨1295, 1303, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_102 :
    b6r1_03a_odBoxOk 1
      ⟨1303, 1311, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_103 :
    b6r1_03a_odBoxOk 1
      ⟨1311, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_104 :
    b6r1_03a_odBoxOk 1
      ⟨1319, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_105 :
    b6r1_03a_odBoxOk 1
      ⟨1327, 1343, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_106 :
    b6r1_03a_odBoxOk 1
      ⟨1343, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_107 :
    b6r1_03a_odBoxOk 1
      ⟨1359, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_108 :
    b6r1_03a_odBoxOk 1
      ⟨1375, 1391, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_109 :
    b6r1_03a_odBoxOk 1
      ⟨1391, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_110 :
    b6r1_03a_odBoxOk 1
      ⟨1407, 1423, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_111 :
    b6r1_03a_odBoxOk 1
      ⟨1423, 1439, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_112 :
    b6r1_03a_odBoxOk 1
      ⟨1439, 1455, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_113 :
    b6r1_03a_odBoxOk 1
      ⟨1455, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_114 :
    b6r1_03a_odBoxOk 1
      ⟨1471, 1487, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_115 :
    b6r1_03a_odBoxOk 1
      ⟨1487, 1503, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_116 :
    b6r1_03a_odBoxOk 1
      ⟨1503, 1519, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_117 :
    b6r1_03a_odBoxOk 1
      ⟨1519, 1535, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_118 :
    b6r1_03a_odBoxOk 1
      ⟨1535, 1551, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_119 :
    b6r1_03a_odBoxOk 1
      ⟨1551, 1583, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_120 :
    b6r1_03a_odBoxOk 1
      ⟨1583, 1615, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_121 :
    b6r1_03a_odBoxOk 1
      ⟨1615, 1647, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_122 :
    b6r1_03a_odBoxOk 1
      ⟨1647, 1679, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_123 :
    b6r1_03a_odBoxOk 1
      ⟨1679, 1711, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_124 :
    b6r1_03a_odBoxOk 1
      ⟨1711, 1743, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_125 :
    b6r1_03a_odBoxOk 1
      ⟨1743, 1775, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_126 :
    b6r1_03a_odBoxOk 1
      ⟨1775, 1807, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_127 :
    b6r1_03a_odBoxOk 1
      ⟨1807, 1839, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_128 :
    b6r1_03a_odBoxOk 1
      ⟨1839, 1871, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_129 :
    b6r1_03a_odBoxOk 1
      ⟨1871, 1903, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_130 :
    b6r1_03a_odBoxOk 1
      ⟨1903, 1935, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_131 :
    b6r1_03a_odBoxOk 1
      ⟨1935, 1967, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_132 :
    b6r1_03a_odBoxOk 1
      ⟨1967, 1999, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_133 :
    b6r1_03a_odBoxOk 1
      ⟨1999, 2031, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_134 :
    b6r1_03a_odBoxOk 1
      ⟨2031, 2063, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_135 :
    b6r1_03a_odBoxOk 1
      ⟨2063, 2127, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_136 :
    b6r1_03a_odBoxOk 1
      ⟨2127, 2191, 128, 32, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_137 :
    b6r1_03a_odBoxOk 1
      ⟨2191, 2255, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_138 :
    b6r1_03a_odBoxOk 1
      ⟨2255, 2319, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_139 :
    b6r1_03a_odBoxOk 1
      ⟨2319, 2383, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_140 :
    b6r1_03a_odBoxOk 1
      ⟨2383, 2447, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_141 :
    b6r1_03a_odBoxOk 1
      ⟨2447, 2511, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_142 :
    b6r1_03a_odBoxOk 1
      ⟨2511, 2575, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_143 :
    b6r1_03a_odBoxOk 1
      ⟨2575, 2639, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_144 :
    b6r1_03a_odBoxOk 1
      ⟨2639, 2703, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_145 :
    b6r1_03a_odBoxOk 1
      ⟨2703, 2767, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_146 :
    b6r1_03a_odBoxOk 1
      ⟨2767, 2831, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_147 :
    b6r1_03a_odBoxOk 1
      ⟨2831, 2895, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_148 :
    b6r1_03a_odBoxOk 1
      ⟨2895, 2959, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_149 :
    b6r1_03a_odBoxOk 1
      ⟨2959, 3023, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_150 :
    b6r1_03a_odBoxOk 1
      ⟨3023, 3087, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_151 :
    b6r1_03a_odBoxOk 1
      ⟨3087, 3151, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_152 :
    b6r1_03a_odBoxOk 1
      ⟨3151, 3215, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_153 :
    b6r1_03a_odBoxOk 1
      ⟨3215, 3343, 128, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_154 :
    b6r1_03a_odBoxOk 1
      ⟨3343, 3471, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_155 :
    b6r1_03a_odBoxOk 1
      ⟨3471, 3599, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_156 :
    b6r1_03a_odBoxOk 1
      ⟨3599, 3727, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_157 :
    b6r1_03a_odBoxOk 1
      ⟨3727, 3855, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_158 :
    b6r1_03a_odBoxOk 1
      ⟨3855, 3983, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_159 :
    b6r1_03a_odBoxOk 1
      ⟨3983, 4111, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_160 :
    b6r1_03a_odBoxOk 1
      ⟨4111, 4239, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_161 :
    b6r1_03a_odBoxOk 1
      ⟨4239, 4367, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_162 :
    b6r1_03a_odBoxOk 1
      ⟨4367, 4495, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_163 :
    b6r1_03a_odBoxOk 1
      ⟨4495, 4623, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_164 :
    b6r1_03a_odBoxOk 1
      ⟨4623, 4751, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_165 :
    b6r1_03a_odBoxOk 1
      ⟨4751, 4879, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_166 :
    b6r1_03a_odBoxOk 1
      ⟨4879, 5007, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_167 :
    b6r1_03a_odBoxOk 1
      ⟨5007, 5135, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_168 :
    b6r1_03a_odBoxOk 1
      ⟨5135, 5263, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_169 :
    b6r1_03a_odBoxOk 1
      ⟨5263, 5391, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_170 :
    b6r1_03a_odBoxOk 1
      ⟨5391, 5519, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_171 :
    b6r1_03a_odBoxOk 1
      ⟨5519, 5647, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_172 :
    b6r1_03a_odBoxOk 1
      ⟨5647, 5903, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_173 :
    b6r1_03a_odBoxOk 1
      ⟨5903, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03a_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_pPos b6r1_03a_pNeg b6r1_03a_pPosCol b6r1_03a_pNegCol
      10354 10361 27940 27950 20000 1
      48 1
      1095 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_pPos b6r1_03a_pNeg b6r1_03a_pPosCol b6r1_03a_pNegCol
      10354 10361 27940 27950 20000 1
      48 1
      2 1 (b6r1_03a_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_59 <|
  hr
private theorem b6r1_03a_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_pPos b6r1_03a_pNeg b6r1_03a_pPosCol b6r1_03a_pNegCol
      10354 10361 27940 27950 20000 1
      48 1
      1583 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_pPos b6r1_03a_pNeg b6r1_03a_pPosCol b6r1_03a_pNegCol
      10354 10361 27940 27950 20000 1
      48 1
      1095 128 (b6r1_03a_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_119 <|
  hr
private theorem b6r1_03a_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_pPos b6r1_03a_pNeg b6r1_03a_pPosCol b6r1_03a_pNegCol
      10354 10361 27940 27950 20000 1
      48 1
      1583 128 b6r1_03a_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_od1_173 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_03a_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_pPos b6r1_03a_pNeg b6r1_03a_pPosCol b6r1_03a_pNegCol
      10354 10361 27940 27950 20000 1
      48 1
      2 1 b6r1_03a_od1_boxes = true :=
  b6r1_03a_od1_ok_s0 <|
  b6r1_03a_od1_ok_s1 <|
  b6r1_03a_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
