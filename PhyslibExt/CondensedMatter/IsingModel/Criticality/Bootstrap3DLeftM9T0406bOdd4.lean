/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0406bCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.391,1.3915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t04_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_06b_od4_0 :
    m9t04_06b_odBoxOk 4
      ⟨320, 321, 64, 43, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_1 :
    m9t04_06b_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_2 :
    m9t04_06b_odBoxOk 4
      ⟨323, 327, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_3 :
    m9t04_06b_odBoxOk 4
      ⟨327, 331, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_4 :
    m9t04_06b_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_5 :
    m9t04_06b_odBoxOk 4
      ⟨339, 347, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_6 :
    m9t04_06b_odBoxOk 4
      ⟨347, 355, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_7 :
    m9t04_06b_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_8 :
    m9t04_06b_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_9 :
    m9t04_06b_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_10 :
    m9t04_06b_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_11 :
    m9t04_06b_odBoxOk 4
      ⟨371, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_12 :
    m9t04_06b_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_13 :
    m9t04_06b_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_14 :
    m9t04_06b_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_15 :
    m9t04_06b_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_16 :
    m9t04_06b_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_17 :
    m9t04_06b_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_18 :
    m9t04_06b_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_19 :
    m9t04_06b_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_20 :
    m9t04_06b_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_21 :
    m9t04_06b_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_22 :
    m9t04_06b_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_23 :
    m9t04_06b_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_24 :
    m9t04_06b_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_25 :
    m9t04_06b_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_26 :
    m9t04_06b_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_27 :
    m9t04_06b_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_28 :
    m9t04_06b_odBoxOk 4
      ⟨787, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_29 :
    m9t04_06b_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_30 :
    m9t04_06b_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_31 :
    m9t04_06b_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_32 :
    m9t04_06b_odBoxOk 4
      ⟨795, 799, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_33 :
    m9t04_06b_odBoxOk 4
      ⟨799, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_34 :
    m9t04_06b_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_35 :
    m9t04_06b_odBoxOk 4
      ⟨807, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_36 :
    m9t04_06b_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_37 :
    m9t04_06b_odBoxOk 4
      ⟨815, 823, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_38 :
    m9t04_06b_odBoxOk 4
      ⟨823, 831, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_39 :
    m9t04_06b_odBoxOk 4
      ⟨831, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_40 :
    m9t04_06b_odBoxOk 4
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_41 :
    m9t04_06b_odBoxOk 4
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_42 :
    m9t04_06b_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_43 :
    m9t04_06b_odBoxOk 4
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_44 :
    m9t04_06b_odBoxOk 4
      ⟨871, 887, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_45 :
    m9t04_06b_odBoxOk 4
      ⟨887, 903, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_46 :
    m9t04_06b_odBoxOk 4
      ⟨903, 919, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_47 :
    m9t04_06b_odBoxOk 4
      ⟨919, 935, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_48 :
    m9t04_06b_odBoxOk 4
      ⟨935, 951, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_49 :
    m9t04_06b_odBoxOk 4
      ⟨951, 967, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_50 :
    m9t04_06b_odBoxOk 4
      ⟨967, 983, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_51 :
    m9t04_06b_odBoxOk 4
      ⟨983, 999, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_52 :
    m9t04_06b_odBoxOk 4
      ⟨999, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_53 :
    m9t04_06b_odBoxOk 4
      ⟨1015, 1031, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_54 :
    m9t04_06b_odBoxOk 4
      ⟨1031, 1047, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_55 :
    m9t04_06b_odBoxOk 4
      ⟨1047, 1063, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_56 :
    m9t04_06b_odBoxOk 4
      ⟨1063, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_57 :
    m9t04_06b_odBoxOk 4
      ⟨1079, 1095, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_58 :
    m9t04_06b_odBoxOk 4
      ⟨1095, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_59 :
    m9t04_06b_odBoxOk 4
      ⟨1111, 1127, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_60 :
    m9t04_06b_odBoxOk 4
      ⟨1127, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_61 :
    m9t04_06b_odBoxOk 4
      ⟨1143, 1159, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_62 :
    m9t04_06b_odBoxOk 4
      ⟨1159, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_63 :
    m9t04_06b_odBoxOk 4
      ⟨1175, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_64 :
    m9t04_06b_odBoxOk 4
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_65 :
    m9t04_06b_odBoxOk 4
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_66 :
    m9t04_06b_odBoxOk 4
      ⟨1223, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_67 :
    m9t04_06b_odBoxOk 4
      ⟨1239, 1255, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_68 :
    m9t04_06b_odBoxOk 4
      ⟨1255, 1271, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_69 :
    m9t04_06b_odBoxOk 4
      ⟨1271, 1287, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_70 :
    m9t04_06b_odBoxOk 4
      ⟨1287, 1303, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_71 :
    m9t04_06b_odBoxOk 4
      ⟨1303, 1319, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_72 :
    m9t04_06b_odBoxOk 4
      ⟨1319, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_73 :
    m9t04_06b_odBoxOk 4
      ⟨1327, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_74 :
    m9t04_06b_odBoxOk 4
      ⟨1335, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_75 :
    m9t04_06b_odBoxOk 4
      ⟨1343, 1351, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_76 :
    m9t04_06b_odBoxOk 4
      ⟨1351, 1359, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_77 :
    m9t04_06b_odBoxOk 4
      ⟨1359, 1367, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_78 :
    m9t04_06b_odBoxOk 4
      ⟨1367, 1375, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_79 :
    m9t04_06b_odBoxOk 4
      ⟨1375, 1383, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_80 :
    m9t04_06b_odBoxOk 4
      ⟨1383, 1391, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_81 :
    m9t04_06b_odBoxOk 4
      ⟨1391, 1399, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_82 :
    m9t04_06b_odBoxOk 4
      ⟨1399, 1407, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_83 :
    m9t04_06b_odBoxOk 4
      ⟨1407, 1415, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_84 :
    m9t04_06b_odBoxOk 4
      ⟨1415, 1419, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_85 :
    m9t04_06b_odBoxOk 4
      ⟨1419, 1423, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_86 :
    m9t04_06b_odBoxOk 4
      ⟨1423, 1427, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_87 :
    m9t04_06b_odBoxOk 4
      ⟨1427, 1431, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_88 :
    m9t04_06b_odBoxOk 4
      ⟨1431, 1435, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_89 :
    m9t04_06b_odBoxOk 4
      ⟨1435, 1439, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_90 :
    m9t04_06b_odBoxOk 4
      ⟨1439, 1447, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_91 :
    m9t04_06b_odBoxOk 4
      ⟨1447, 1455, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_92 :
    m9t04_06b_odBoxOk 4
      ⟨1455, 1463, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_93 :
    m9t04_06b_odBoxOk 4
      ⟨1463, 1471, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_94 :
    m9t04_06b_odBoxOk 4
      ⟨1471, 1479, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_95 :
    m9t04_06b_odBoxOk 4
      ⟨1479, 1487, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_96 :
    m9t04_06b_odBoxOk 4
      ⟨1487, 1495, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_97 :
    m9t04_06b_odBoxOk 4
      ⟨1495, 1503, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_98 :
    m9t04_06b_odBoxOk 4
      ⟨1503, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_99 :
    m9t04_06b_odBoxOk 4
      ⟨1511, 1519, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_100 :
    m9t04_06b_odBoxOk 4
      ⟨1519, 1535, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_101 :
    m9t04_06b_odBoxOk 4
      ⟨1535, 1551, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_102 :
    m9t04_06b_odBoxOk 4
      ⟨1551, 1567, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_103 :
    m9t04_06b_odBoxOk 4
      ⟨1567, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_104 :
    m9t04_06b_odBoxOk 4
      ⟨1583, 1599, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_105 :
    m9t04_06b_odBoxOk 4
      ⟨1599, 1615, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_106 :
    m9t04_06b_odBoxOk 4
      ⟨1615, 1631, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_107 :
    m9t04_06b_odBoxOk 4
      ⟨1631, 1647, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_108 :
    m9t04_06b_odBoxOk 4
      ⟨1647, 1663, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_109 :
    m9t04_06b_odBoxOk 4
      ⟨1663, 1679, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_110 :
    m9t04_06b_odBoxOk 4
      ⟨1679, 1711, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_111 :
    m9t04_06b_odBoxOk 4
      ⟨1711, 1743, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_112 :
    m9t04_06b_odBoxOk 4
      ⟨1743, 1775, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_113 :
    m9t04_06b_odBoxOk 4
      ⟨1775, 1807, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_114 :
    m9t04_06b_odBoxOk 4
      ⟨1807, 1839, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_115 :
    m9t04_06b_odBoxOk 4
      ⟨1839, 1871, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_116 :
    m9t04_06b_odBoxOk 4
      ⟨1871, 1903, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_117 :
    m9t04_06b_odBoxOk 4
      ⟨1903, 1935, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_118 :
    m9t04_06b_odBoxOk 4
      ⟨1935, 1967, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_119 :
    m9t04_06b_odBoxOk 4
      ⟨1967, 1999, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_120 :
    m9t04_06b_odBoxOk 4
      ⟨1999, 2031, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_121 :
    m9t04_06b_odBoxOk 4
      ⟨2031, 2063, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_122 :
    m9t04_06b_odBoxOk 4
      ⟨2063, 2095, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_123 :
    m9t04_06b_odBoxOk 4
      ⟨2095, 2159, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_124 :
    m9t04_06b_odBoxOk 4
      ⟨2159, 2223, 128, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_125 :
    m9t04_06b_odBoxOk 4
      ⟨2223, 2287, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_126 :
    m9t04_06b_odBoxOk 4
      ⟨2287, 2351, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_127 :
    m9t04_06b_odBoxOk 4
      ⟨2351, 2415, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_128 :
    m9t04_06b_odBoxOk 4
      ⟨2415, 2479, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_129 :
    m9t04_06b_odBoxOk 4
      ⟨2479, 2543, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_130 :
    m9t04_06b_odBoxOk 4
      ⟨2543, 2607, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_131 :
    m9t04_06b_odBoxOk 4
      ⟨2607, 2671, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_132 :
    m9t04_06b_odBoxOk 4
      ⟨2671, 2735, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_133 :
    m9t04_06b_odBoxOk 4
      ⟨2735, 2799, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_134 :
    m9t04_06b_odBoxOk 4
      ⟨2799, 2863, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_135 :
    m9t04_06b_odBoxOk 4
      ⟨2863, 2927, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_136 :
    m9t04_06b_odBoxOk 4
      ⟨2927, 2991, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_137 :
    m9t04_06b_odBoxOk 4
      ⟨2991, 3119, 128, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_138 :
    m9t04_06b_odBoxOk 4
      ⟨3119, 3247, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_139 :
    m9t04_06b_odBoxOk 4
      ⟨3247, 3375, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_140 :
    m9t04_06b_odBoxOk 4
      ⟨3375, 3503, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_141 :
    m9t04_06b_odBoxOk 4
      ⟨3503, 3631, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_142 :
    m9t04_06b_odBoxOk 4
      ⟨3631, 3759, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_143 :
    m9t04_06b_odBoxOk 4
      ⟨3759, 3887, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_144 :
    m9t04_06b_odBoxOk 4
      ⟨3887, 4015, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_145 :
    m9t04_06b_odBoxOk 4
      ⟨4015, 4143, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_146 :
    m9t04_06b_odBoxOk 4
      ⟨4143, 4271, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_147 :
    m9t04_06b_odBoxOk 4
      ⟨4271, 4399, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_148 :
    m9t04_06b_odBoxOk 4
      ⟨4399, 4527, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_149 :
    m9t04_06b_odBoxOk 4
      ⟨4527, 4655, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_150 :
    m9t04_06b_odBoxOk 4
      ⟨4655, 4783, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_151 :
    m9t04_06b_odBoxOk 4
      ⟨4783, 4911, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_152 :
    m9t04_06b_odBoxOk 4
      ⟨4911, 5167, 128, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_153 :
    m9t04_06b_odBoxOk 4
      ⟨5167, 5423, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_154 :
    m9t04_06b_odBoxOk 4
      ⟨5423, 5679, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_155 :
    m9t04_06b_odBoxOk 4
      ⟨11358, 11823, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_156 :
    m9t04_06b_odBoxOk 4
      ⟨11823, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 4
      48 1
      1127 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 4
      48 1
      5 1 (m9t04_06b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_59 <|
  hr
private theorem m9t04_06b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 4
      48 1
      1999 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 4
      48 1
      1127 128 (m9t04_06b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_119 <|
  hr
private theorem m9t04_06b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 4
      48 1
      1999 128 m9t04_06b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od4_156 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_06b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 4
      48 1
      5 1 m9t04_06b_od4_boxes = true :=
  m9t04_06b_od4_ok_s0 <|
  m9t04_06b_od4_ok_s1 <|
  m9t04_06b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
