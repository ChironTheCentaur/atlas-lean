/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abaCore

/-!
# Mixed Odd Chunk 4 for `[0.5175,0.517531]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6rsm_02aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02aba_od4_0 :
    b6rsm_02aba_odBoxOk 4
      ⟨160, 161, 32, 43, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_1 :
    b6rsm_02aba_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_2 :
    b6rsm_02aba_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_3 :
    b6rsm_02aba_odBoxOk 4
      ⟨165, 169, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_4 :
    b6rsm_02aba_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_5 :
    b6rsm_02aba_odBoxOk 4
      ⟨173, 177, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_6 :
    b6rsm_02aba_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_7 :
    b6rsm_02aba_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_8 :
    b6rsm_02aba_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_9 :
    b6rsm_02aba_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_10 :
    b6rsm_02aba_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_11 :
    b6rsm_02aba_odBoxOk 4
      ⟨187, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_12 :
    b6rsm_02aba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_13 :
    b6rsm_02aba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_14 :
    b6rsm_02aba_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_15 :
    b6rsm_02aba_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_16 :
    b6rsm_02aba_odBoxOk 4
      ⟨193, 194, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_17 :
    b6rsm_02aba_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_18 :
    b6rsm_02aba_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_19 :
    b6rsm_02aba_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_20 :
    b6rsm_02aba_odBoxOk 4
      ⟨391, 392, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_21 :
    b6rsm_02aba_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_22 :
    b6rsm_02aba_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_23 :
    b6rsm_02aba_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_24 :
    b6rsm_02aba_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_25 :
    b6rsm_02aba_odBoxOk 4
      ⟨788, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_26 :
    b6rsm_02aba_odBoxOk 4
      ⟨789, 791, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_27 :
    b6rsm_02aba_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_28 :
    b6rsm_02aba_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_29 :
    b6rsm_02aba_odBoxOk 4
      ⟨795, 799, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_30 :
    b6rsm_02aba_odBoxOk 4
      ⟨799, 803, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_31 :
    b6rsm_02aba_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_32 :
    b6rsm_02aba_odBoxOk 4
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_33 :
    b6rsm_02aba_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_34 :
    b6rsm_02aba_odBoxOk 4
      ⟨815, 823, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_35 :
    b6rsm_02aba_odBoxOk 4
      ⟨823, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_36 :
    b6rsm_02aba_odBoxOk 4
      ⟨831, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_37 :
    b6rsm_02aba_odBoxOk 4
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_38 :
    b6rsm_02aba_odBoxOk 4
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_39 :
    b6rsm_02aba_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_40 :
    b6rsm_02aba_odBoxOk 4
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_41 :
    b6rsm_02aba_odBoxOk 4
      ⟨871, 887, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_42 :
    b6rsm_02aba_odBoxOk 4
      ⟨887, 903, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_43 :
    b6rsm_02aba_odBoxOk 4
      ⟨903, 919, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_44 :
    b6rsm_02aba_odBoxOk 4
      ⟨919, 935, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_45 :
    b6rsm_02aba_odBoxOk 4
      ⟨935, 951, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_46 :
    b6rsm_02aba_odBoxOk 4
      ⟨951, 967, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_47 :
    b6rsm_02aba_odBoxOk 4
      ⟨967, 983, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_48 :
    b6rsm_02aba_odBoxOk 4
      ⟨983, 999, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_49 :
    b6rsm_02aba_odBoxOk 4
      ⟨999, 1015, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_50 :
    b6rsm_02aba_odBoxOk 4
      ⟨1015, 1031, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_51 :
    b6rsm_02aba_odBoxOk 4
      ⟨1031, 1047, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_52 :
    b6rsm_02aba_odBoxOk 4
      ⟨1047, 1063, 128, 40, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_53 :
    b6rsm_02aba_odBoxOk 4
      ⟨1063, 1079, 128, 40, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_54 :
    b6rsm_02aba_odBoxOk 4
      ⟨1079, 1095, 128, 40, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_55 :
    b6rsm_02aba_odBoxOk 4
      ⟨1095, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_56 :
    b6rsm_02aba_odBoxOk 4
      ⟨1111, 1127, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_57 :
    b6rsm_02aba_odBoxOk 4
      ⟨1127, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_58 :
    b6rsm_02aba_odBoxOk 4
      ⟨1143, 1159, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_59 :
    b6rsm_02aba_odBoxOk 4
      ⟨1159, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_60 :
    b6rsm_02aba_odBoxOk 4
      ⟨1175, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_61 :
    b6rsm_02aba_odBoxOk 4
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_62 :
    b6rsm_02aba_odBoxOk 4
      ⟨1207, 1223, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_63 :
    b6rsm_02aba_odBoxOk 4
      ⟨1223, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_64 :
    b6rsm_02aba_odBoxOk 4
      ⟨1239, 1255, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_65 :
    b6rsm_02aba_odBoxOk 4
      ⟨1255, 1271, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_66 :
    b6rsm_02aba_odBoxOk 4
      ⟨1271, 1287, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_67 :
    b6rsm_02aba_odBoxOk 4
      ⟨1287, 1303, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_68 :
    b6rsm_02aba_odBoxOk 4
      ⟨1303, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_69 :
    b6rsm_02aba_odBoxOk 4
      ⟨1311, 1319, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_70 :
    b6rsm_02aba_odBoxOk 4
      ⟨1319, 1327, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_71 :
    b6rsm_02aba_odBoxOk 4
      ⟨1327, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_72 :
    b6rsm_02aba_odBoxOk 4
      ⟨1335, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_73 :
    b6rsm_02aba_odBoxOk 4
      ⟨1343, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_74 :
    b6rsm_02aba_odBoxOk 4
      ⟨1351, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_75 :
    b6rsm_02aba_odBoxOk 4
      ⟨1359, 1367, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_76 :
    b6rsm_02aba_odBoxOk 4
      ⟨1367, 1375, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_77 :
    b6rsm_02aba_odBoxOk 4
      ⟨1375, 1383, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_78 :
    b6rsm_02aba_odBoxOk 4
      ⟨1383, 1391, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_79 :
    b6rsm_02aba_odBoxOk 4
      ⟨1391, 1399, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_80 :
    b6rsm_02aba_odBoxOk 4
      ⟨1399, 1407, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_81 :
    b6rsm_02aba_odBoxOk 4
      ⟨1407, 1415, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_82 :
    b6rsm_02aba_odBoxOk 4
      ⟨1415, 1423, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_83 :
    b6rsm_02aba_odBoxOk 4
      ⟨1423, 1431, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_84 :
    b6rsm_02aba_odBoxOk 4
      ⟨1431, 1439, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_85 :
    b6rsm_02aba_odBoxOk 4
      ⟨1439, 1447, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_86 :
    b6rsm_02aba_odBoxOk 4
      ⟨1447, 1455, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_87 :
    b6rsm_02aba_odBoxOk 4
      ⟨1455, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_88 :
    b6rsm_02aba_odBoxOk 4
      ⟨1463, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_89 :
    b6rsm_02aba_odBoxOk 4
      ⟨1471, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_90 :
    b6rsm_02aba_odBoxOk 4
      ⟨1479, 1487, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_91 :
    b6rsm_02aba_odBoxOk 4
      ⟨1487, 1503, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_92 :
    b6rsm_02aba_odBoxOk 4
      ⟨1503, 1519, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_93 :
    b6rsm_02aba_odBoxOk 4
      ⟨1519, 1535, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_94 :
    b6rsm_02aba_odBoxOk 4
      ⟨1535, 1551, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_95 :
    b6rsm_02aba_odBoxOk 4
      ⟨1551, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_96 :
    b6rsm_02aba_odBoxOk 4
      ⟨1567, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_97 :
    b6rsm_02aba_odBoxOk 4
      ⟨1583, 1599, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_98 :
    b6rsm_02aba_odBoxOk 4
      ⟨1599, 1615, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_99 :
    b6rsm_02aba_odBoxOk 4
      ⟨1615, 1631, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_100 :
    b6rsm_02aba_odBoxOk 4
      ⟨1631, 1647, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_101 :
    b6rsm_02aba_odBoxOk 4
      ⟨1647, 1679, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_102 :
    b6rsm_02aba_odBoxOk 4
      ⟨1679, 1711, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_103 :
    b6rsm_02aba_odBoxOk 4
      ⟨1711, 1743, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_104 :
    b6rsm_02aba_odBoxOk 4
      ⟨1743, 1775, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_105 :
    b6rsm_02aba_odBoxOk 4
      ⟨1775, 1807, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_106 :
    b6rsm_02aba_odBoxOk 4
      ⟨1807, 1839, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_107 :
    b6rsm_02aba_odBoxOk 4
      ⟨1839, 1871, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_108 :
    b6rsm_02aba_odBoxOk 4
      ⟨1871, 1903, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_109 :
    b6rsm_02aba_odBoxOk 4
      ⟨1903, 1935, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_110 :
    b6rsm_02aba_odBoxOk 4
      ⟨1935, 1967, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_111 :
    b6rsm_02aba_odBoxOk 4
      ⟨1967, 1999, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_112 :
    b6rsm_02aba_odBoxOk 4
      ⟨1999, 2031, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_113 :
    b6rsm_02aba_odBoxOk 4
      ⟨2031, 2095, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_114 :
    b6rsm_02aba_odBoxOk 4
      ⟨2095, 2159, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_115 :
    b6rsm_02aba_odBoxOk 4
      ⟨2159, 2223, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_116 :
    b6rsm_02aba_odBoxOk 4
      ⟨2223, 2287, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_117 :
    b6rsm_02aba_odBoxOk 4
      ⟨2287, 2351, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_118 :
    b6rsm_02aba_odBoxOk 4
      ⟨2351, 2415, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_119 :
    b6rsm_02aba_odBoxOk 4
      ⟨2415, 2479, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_120 :
    b6rsm_02aba_odBoxOk 4
      ⟨2479, 2543, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_121 :
    b6rsm_02aba_odBoxOk 4
      ⟨2543, 2607, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_122 :
    b6rsm_02aba_odBoxOk 4
      ⟨2607, 2671, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_123 :
    b6rsm_02aba_odBoxOk 4
      ⟨2671, 2735, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_124 :
    b6rsm_02aba_odBoxOk 4
      ⟨2735, 2799, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_125 :
    b6rsm_02aba_odBoxOk 4
      ⟨2799, 2863, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_126 :
    b6rsm_02aba_odBoxOk 4
      ⟨2863, 2991, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_127 :
    b6rsm_02aba_odBoxOk 4
      ⟨2991, 3119, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_128 :
    b6rsm_02aba_odBoxOk 4
      ⟨3119, 3247, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_129 :
    b6rsm_02aba_odBoxOk 4
      ⟨3247, 3375, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_130 :
    b6rsm_02aba_odBoxOk 4
      ⟨3375, 3503, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_131 :
    b6rsm_02aba_odBoxOk 4
      ⟨3503, 3631, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_132 :
    b6rsm_02aba_odBoxOk 4
      ⟨3631, 3759, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_133 :
    b6rsm_02aba_odBoxOk 4
      ⟨3759, 3887, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_134 :
    b6rsm_02aba_odBoxOk 4
      ⟨3887, 4015, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_135 :
    b6rsm_02aba_odBoxOk 4
      ⟨4015, 4143, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_136 :
    b6rsm_02aba_odBoxOk 4
      ⟨4143, 4271, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_137 :
    b6rsm_02aba_odBoxOk 4
      ⟨4271, 4399, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_138 :
    b6rsm_02aba_odBoxOk 4
      ⟨4399, 4527, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_139 :
    b6rsm_02aba_odBoxOk 4
      ⟨4527, 4655, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_140 :
    b6rsm_02aba_odBoxOk 4
      ⟨4655, 4911, 128, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_141 :
    b6rsm_02aba_odBoxOk 4
      ⟨4911, 5167, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_142 :
    b6rsm_02aba_odBoxOk 4
      ⟨5167, 5423, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_143 :
    b6rsm_02aba_odBoxOk 4
      ⟨5423, 5679, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_144 :
    b6rsm_02aba_odBoxOk 4
      ⟨11358, 11823, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_145 :
    b6rsm_02aba_odBoxOk 4
      ⟨11823, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_pPos b6rsm_02aba_pNeg b6rsm_02aba_pPosCol b6rsm_02aba_pNegCol
      82800 82805 223968 223984 160000 4
      48 1
      1175 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_pPos b6rsm_02aba_pNeg b6rsm_02aba_pPosCol b6rsm_02aba_pNegCol
      82800 82805 223968 223984 160000 4
      48 1
      5 1 (b6rsm_02aba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_59 <|
  hr
private theorem b6rsm_02aba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_pPos b6rsm_02aba_pNeg b6rsm_02aba_pPosCol b6rsm_02aba_pNegCol
      82800 82805 223968 223984 160000 4
      48 1
      2479 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_pPos b6rsm_02aba_pNeg b6rsm_02aba_pPosCol b6rsm_02aba_pNegCol
      82800 82805 223968 223984 160000 4
      48 1
      1175 128 (b6rsm_02aba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_119 <|
  hr
private theorem b6rsm_02aba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_pPos b6rsm_02aba_pNeg b6rsm_02aba_pPosCol b6rsm_02aba_pNegCol
      82800 82805 223968 223984 160000 4
      48 1
      2479 128 b6rsm_02aba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_od4_145 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rsm_02aba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_pPos b6rsm_02aba_pNeg b6rsm_02aba_pPosCol b6rsm_02aba_pNegCol
      82800 82805 223968 223984 160000 4
      48 1
      5 1 b6rsm_02aba_od4_boxes = true :=
  b6rsm_02aba_od4_ok_s0 <|
  b6rsm_02aba_od4_ok_s1 <|
  b6rsm_02aba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
