/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbaaCore

/-!
# Mixed Odd Chunk 4 for `[0.51675,0.516875]x[1.386,1.38625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t02_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04bbaa_od4_0 :
    m9t02_04bbaa_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_1 :
    m9t02_04bbaa_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_2 :
    m9t02_04bbaa_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_3 :
    m9t02_04bbaa_odBoxOk 4
      ⟨165, 169, 32, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_4 :
    m9t02_04bbaa_odBoxOk 4
      ⟨169, 173, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_5 :
    m9t02_04bbaa_odBoxOk 4
      ⟨173, 177, 32, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_6 :
    m9t02_04bbaa_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_7 :
    m9t02_04bbaa_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_8 :
    m9t02_04bbaa_odBoxOk 4
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_9 :
    m9t02_04bbaa_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_10 :
    m9t02_04bbaa_odBoxOk 4
      ⟨185, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_11 :
    m9t02_04bbaa_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_12 :
    m9t02_04bbaa_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_13 :
    m9t02_04bbaa_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_14 :
    m9t02_04bbaa_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_15 :
    m9t02_04bbaa_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_16 :
    m9t02_04bbaa_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_17 :
    m9t02_04bbaa_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_18 :
    m9t02_04bbaa_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_19 :
    m9t02_04bbaa_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_20 :
    m9t02_04bbaa_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_21 :
    m9t02_04bbaa_odBoxOk 4
      ⟨390, 391, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_22 :
    m9t02_04bbaa_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_23 :
    m9t02_04bbaa_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_24 :
    m9t02_04bbaa_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_25 :
    m9t02_04bbaa_odBoxOk 4
      ⟨785, 787, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_26 :
    m9t02_04bbaa_odBoxOk 4
      ⟨787, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_27 :
    m9t02_04bbaa_odBoxOk 4
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_28 :
    m9t02_04bbaa_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_29 :
    m9t02_04bbaa_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_30 :
    m9t02_04bbaa_odBoxOk 4
      ⟨795, 799, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_31 :
    m9t02_04bbaa_odBoxOk 4
      ⟨799, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_32 :
    m9t02_04bbaa_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_33 :
    m9t02_04bbaa_odBoxOk 4
      ⟨807, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_34 :
    m9t02_04bbaa_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_35 :
    m9t02_04bbaa_odBoxOk 4
      ⟨815, 823, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_36 :
    m9t02_04bbaa_odBoxOk 4
      ⟨823, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_37 :
    m9t02_04bbaa_odBoxOk 4
      ⟨831, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_38 :
    m9t02_04bbaa_odBoxOk 4
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_39 :
    m9t02_04bbaa_odBoxOk 4
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_40 :
    m9t02_04bbaa_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_41 :
    m9t02_04bbaa_odBoxOk 4
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_42 :
    m9t02_04bbaa_odBoxOk 4
      ⟨871, 879, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_43 :
    m9t02_04bbaa_odBoxOk 4
      ⟨879, 895, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_44 :
    m9t02_04bbaa_odBoxOk 4
      ⟨895, 911, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_45 :
    m9t02_04bbaa_odBoxOk 4
      ⟨911, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_46 :
    m9t02_04bbaa_odBoxOk 4
      ⟨927, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_47 :
    m9t02_04bbaa_odBoxOk 4
      ⟨943, 959, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_48 :
    m9t02_04bbaa_odBoxOk 4
      ⟨959, 975, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_49 :
    m9t02_04bbaa_odBoxOk 4
      ⟨975, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_50 :
    m9t02_04bbaa_odBoxOk 4
      ⟨991, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_51 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1007, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_52 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1023, 1039, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_53 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1039, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_54 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1055, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_55 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1071, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_56 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_57 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_58 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_59 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_60 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1151, 1167, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_61 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1167, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_62 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1183, 1199, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_63 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1199, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_64 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1215, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_65 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1231, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_66 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1247, 1263, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_67 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1263, 1279, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_68 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1279, 1295, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_69 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1295, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_70 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1303, 1311, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_71 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1311, 1319, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_72 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1319, 1327, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_73 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1327, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_74 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1335, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_75 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1343, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_76 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1351, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_77 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1359, 1367, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_78 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1367, 1375, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_79 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1375, 1383, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_80 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1383, 1391, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_81 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1391, 1399, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_82 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1399, 1407, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_83 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1407, 1415, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_84 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1415, 1423, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_85 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1423, 1431, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_86 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1431, 1439, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_87 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1439, 1447, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_88 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1447, 1455, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_89 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1455, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_90 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1463, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_91 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1471, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_92 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1479, 1495, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_93 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1495, 1511, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_94 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1511, 1527, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_95 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1527, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_96 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1543, 1559, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_97 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1559, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_98 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1575, 1591, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_99 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1591, 1607, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_100 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1607, 1623, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_101 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1623, 1639, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_102 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1639, 1671, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_103 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1671, 1703, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_104 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1703, 1735, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_105 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1735, 1767, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_106 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1767, 1799, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_107 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1799, 1831, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_108 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1831, 1863, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_109 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1863, 1895, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_110 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1895, 1927, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_111 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1927, 1959, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_112 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1959, 1991, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_113 :
    m9t02_04bbaa_odBoxOk 4
      ⟨1991, 2023, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_114 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2023, 2087, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_115 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2087, 2151, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_116 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2151, 2215, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_117 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2215, 2279, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_118 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2279, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_119 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2343, 2407, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_120 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2407, 2471, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_121 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2471, 2535, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_122 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2535, 2599, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_123 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2599, 2663, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_124 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2663, 2727, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_125 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2727, 2791, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_126 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2791, 2855, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_127 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2855, 2983, 128, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_128 :
    m9t02_04bbaa_odBoxOk 4
      ⟨2983, 3111, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_129 :
    m9t02_04bbaa_odBoxOk 4
      ⟨3111, 3239, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_130 :
    m9t02_04bbaa_odBoxOk 4
      ⟨3239, 3367, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_131 :
    m9t02_04bbaa_odBoxOk 4
      ⟨3367, 3495, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_132 :
    m9t02_04bbaa_odBoxOk 4
      ⟨3495, 3623, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_133 :
    m9t02_04bbaa_odBoxOk 4
      ⟨3623, 3751, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_134 :
    m9t02_04bbaa_odBoxOk 4
      ⟨3751, 3879, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_135 :
    m9t02_04bbaa_odBoxOk 4
      ⟨3879, 4007, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_136 :
    m9t02_04bbaa_odBoxOk 4
      ⟨4007, 4135, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_137 :
    m9t02_04bbaa_odBoxOk 4
      ⟨4135, 4263, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_138 :
    m9t02_04bbaa_odBoxOk 4
      ⟨4263, 4391, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_139 :
    m9t02_04bbaa_odBoxOk 4
      ⟨4391, 4519, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_140 :
    m9t02_04bbaa_odBoxOk 4
      ⟨4519, 4647, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_141 :
    m9t02_04bbaa_odBoxOk 4
      ⟨4647, 4903, 128, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_142 :
    m9t02_04bbaa_odBoxOk 4
      ⟨4903, 5159, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_143 :
    m9t02_04bbaa_odBoxOk 4
      ⟨5159, 5415, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_144 :
    m9t02_04bbaa_odBoxOk 4
      ⟨5415, 5671, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_145 :
    m9t02_04bbaa_odBoxOk 4
      ⟨11342, 11815, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_146 :
    m9t02_04bbaa_odBoxOk 4
      ⟨11815, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 4
      48 1
      1151 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 4
      48 1
      5 1 (m9t02_04bbaa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_59 <|
  hr
private theorem m9t02_04bbaa_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 4
      48 1
      2407 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 4
      48 1
      1151 128 (m9t02_04bbaa_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_119 <|
  hr
private theorem m9t02_04bbaa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 4
      48 1
      2407 128 m9t02_04bbaa_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od4_146 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_04bbaa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 4
      48 1
      5 1 m9t02_04bbaa_od4_boxes = true :=
  m9t02_04bbaa_od4_ok_s0 <|
  m9t02_04bbaa_od4_ok_s1 <|
  m9t02_04bbaa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
