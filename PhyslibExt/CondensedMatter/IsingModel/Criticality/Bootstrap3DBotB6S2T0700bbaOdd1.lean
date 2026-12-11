/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bbaCore

/-!
# Mixed Odd Chunk 1 for `[0.518225,0.5184]x[1.3955,1.39575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6s2t7_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00bba_od1_0 :
    b6s2t7_00bba_odBoxOk 1
      ⟨256, 257, 128, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_1 :
    b6s2t7_00bba_odBoxOk 1
      ⟨257, 259, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_2 :
    b6s2t7_00bba_odBoxOk 1
      ⟨259, 263, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_3 :
    b6s2t7_00bba_odBoxOk 1
      ⟨263, 271, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_4 :
    b6s2t7_00bba_odBoxOk 1
      ⟨271, 287, 128, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_5 :
    b6s2t7_00bba_odBoxOk 1
      ⟨287, 303, 128, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_6 :
    b6s2t7_00bba_odBoxOk 1
      ⟨303, 319, 128, 46, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_7 :
    b6s2t7_00bba_odBoxOk 1
      ⟨319, 335, 128, 46, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_8 :
    b6s2t7_00bba_odBoxOk 1
      ⟨335, 351, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_9 :
    b6s2t7_00bba_odBoxOk 1
      ⟨351, 367, 128, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_10 :
    b6s2t7_00bba_odBoxOk 1
      ⟨367, 383, 128, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_11 :
    b6s2t7_00bba_odBoxOk 1
      ⟨383, 399, 128, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_12 :
    b6s2t7_00bba_odBoxOk 1
      ⟨399, 415, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_13 :
    b6s2t7_00bba_odBoxOk 1
      ⟨415, 431, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_14 :
    b6s2t7_00bba_odBoxOk 1
      ⟨431, 447, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_15 :
    b6s2t7_00bba_odBoxOk 1
      ⟨447, 463, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_16 :
    b6s2t7_00bba_odBoxOk 1
      ⟨463, 479, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_17 :
    b6s2t7_00bba_odBoxOk 1
      ⟨479, 495, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_18 :
    b6s2t7_00bba_odBoxOk 1
      ⟨495, 511, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_19 :
    b6s2t7_00bba_odBoxOk 1
      ⟨511, 527, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_20 :
    b6s2t7_00bba_odBoxOk 1
      ⟨527, 543, 128, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_21 :
    b6s2t7_00bba_odBoxOk 1
      ⟨543, 559, 128, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_22 :
    b6s2t7_00bba_odBoxOk 1
      ⟨559, 575, 128, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_23 :
    b6s2t7_00bba_odBoxOk 1
      ⟨575, 591, 128, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_24 :
    b6s2t7_00bba_odBoxOk 1
      ⟨591, 607, 128, 44, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_25 :
    b6s2t7_00bba_odBoxOk 1
      ⟨607, 623, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_26 :
    b6s2t7_00bba_odBoxOk 1
      ⟨623, 639, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_27 :
    b6s2t7_00bba_odBoxOk 1
      ⟨639, 655, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_28 :
    b6s2t7_00bba_odBoxOk 1
      ⟨655, 671, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_29 :
    b6s2t7_00bba_odBoxOk 1
      ⟨671, 687, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_30 :
    b6s2t7_00bba_odBoxOk 1
      ⟨687, 703, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_31 :
    b6s2t7_00bba_odBoxOk 1
      ⟨703, 719, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_32 :
    b6s2t7_00bba_odBoxOk 1
      ⟨719, 735, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_33 :
    b6s2t7_00bba_odBoxOk 1
      ⟨735, 751, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_34 :
    b6s2t7_00bba_odBoxOk 1
      ⟨751, 767, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_35 :
    b6s2t7_00bba_odBoxOk 1
      ⟨767, 783, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_36 :
    b6s2t7_00bba_odBoxOk 1
      ⟨783, 799, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_37 :
    b6s2t7_00bba_odBoxOk 1
      ⟨799, 815, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_38 :
    b6s2t7_00bba_odBoxOk 1
      ⟨815, 831, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_39 :
    b6s2t7_00bba_odBoxOk 1
      ⟨831, 847, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_40 :
    b6s2t7_00bba_odBoxOk 1
      ⟨847, 863, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_41 :
    b6s2t7_00bba_odBoxOk 1
      ⟨863, 879, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_42 :
    b6s2t7_00bba_odBoxOk 1
      ⟨879, 895, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_43 :
    b6s2t7_00bba_odBoxOk 1
      ⟨895, 911, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_44 :
    b6s2t7_00bba_odBoxOk 1
      ⟨911, 927, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_45 :
    b6s2t7_00bba_odBoxOk 1
      ⟨927, 943, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_46 :
    b6s2t7_00bba_odBoxOk 1
      ⟨943, 959, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_47 :
    b6s2t7_00bba_odBoxOk 1
      ⟨959, 975, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_48 :
    b6s2t7_00bba_odBoxOk 1
      ⟨975, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_49 :
    b6s2t7_00bba_odBoxOk 1
      ⟨991, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_50 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1007, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_51 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1023, 1039, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_52 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1039, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_53 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1055, 1071, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_54 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_55 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_56 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_57 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1095, 1103, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_58 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1103, 1111, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_59 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1111, 1119, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_60 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1119, 1127, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_61 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1127, 1135, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_62 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1135, 1143, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_63 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1143, 1151, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_64 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1151, 1159, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_65 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1159, 1167, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_66 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1167, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_67 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1175, 1183, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_68 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1183, 1191, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_69 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1191, 1199, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_70 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1199, 1207, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_71 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1207, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_72 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1215, 1223, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_73 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1223, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_74 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1231, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_75 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1239, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_76 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1247, 1255, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_77 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1255, 1271, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_78 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1271, 1287, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_79 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1287, 1303, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_80 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1303, 1319, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_81 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1319, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_82 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1335, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_83 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1351, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_84 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1367, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_85 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1383, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_86 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1399, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_87 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1415, 1431, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_88 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1431, 1447, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_89 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1447, 1479, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_90 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1479, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_91 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1511, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_92 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1543, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_93 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1575, 1607, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_94 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1607, 1639, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_95 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1639, 1671, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_96 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1671, 1703, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_97 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1703, 1735, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_98 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1735, 1767, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_99 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1767, 1799, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_100 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1799, 1831, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_101 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1831, 1895, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_102 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1895, 1959, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_103 :
    b6s2t7_00bba_odBoxOk 1
      ⟨1959, 2023, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_104 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2023, 2087, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_105 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2087, 2151, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_106 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2151, 2215, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_107 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2215, 2279, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_108 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2279, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_109 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2343, 2407, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_110 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2407, 2471, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_111 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2471, 2535, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_112 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2535, 2599, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_113 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2599, 2727, 128, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_114 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2727, 2855, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_115 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2855, 2983, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_116 :
    b6s2t7_00bba_odBoxOk 1
      ⟨2983, 3111, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_117 :
    b6s2t7_00bba_odBoxOk 1
      ⟨3111, 3239, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_118 :
    b6s2t7_00bba_odBoxOk 1
      ⟨3239, 3367, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_119 :
    b6s2t7_00bba_odBoxOk 1
      ⟨3367, 3495, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_120 :
    b6s2t7_00bba_odBoxOk 1
      ⟨3495, 3623, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_121 :
    b6s2t7_00bba_odBoxOk 1
      ⟨3623, 3751, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_122 :
    b6s2t7_00bba_odBoxOk 1
      ⟨3751, 3879, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_123 :
    b6s2t7_00bba_odBoxOk 1
      ⟨3879, 4007, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_124 :
    b6s2t7_00bba_odBoxOk 1
      ⟨4007, 4135, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_125 :
    b6s2t7_00bba_odBoxOk 1
      ⟨4135, 4263, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_126 :
    b6s2t7_00bba_odBoxOk 1
      ⟨4263, 4519, 128, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_127 :
    b6s2t7_00bba_odBoxOk 1
      ⟨4519, 4775, 128, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_128 :
    b6s2t7_00bba_odBoxOk 1
      ⟨4775, 5031, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_129 :
    b6s2t7_00bba_odBoxOk 1
      ⟨5031, 5287, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_130 :
    b6s2t7_00bba_odBoxOk 1
      ⟨5287, 5543, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_131 :
    b6s2t7_00bba_odBoxOk 1
      ⟨5543, 5799, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_132 :
    b6s2t7_00bba_odBoxOk 1
      ⟨5799, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 1
      48 1
      1119 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 1
      48 1
      2 1 (b6s2t7_00bba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_59 <|
  hr
private theorem b6s2t7_00bba_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 1
      48 1
      3495 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 1
      48 1
      1119 128 (b6s2t7_00bba_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_119 <|
  hr
private theorem b6s2t7_00bba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 1
      48 1
      3495 128 b6s2t7_00bba_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od1_132 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2t7_00bba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 1
      48 1
      2 1 b6s2t7_00bba_od1_boxes = true :=
  b6s2t7_00bba_od1_ok_s0 <|
  b6s2t7_00bba_od1_ok_s1 <|
  b6s2t7_00bba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
