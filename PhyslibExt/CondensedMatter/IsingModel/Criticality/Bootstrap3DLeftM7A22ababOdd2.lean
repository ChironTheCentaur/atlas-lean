/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22ababCore

/-!
# Mixed Odd Chunk 2 for `[0.514625,0.515]x[1.22,1.22125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_22abab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_22abab_od2_0 :
    m7a_22abab_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_1 :
    m7a_22abab_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_2 :
    m7a_22abab_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_3 :
    m7a_22abab_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_4 :
    m7a_22abab_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_5 :
    m7a_22abab_odBoxOk 2
      ⟨105, 106, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_6 :
    m7a_22abab_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_7 :
    m7a_22abab_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_8 :
    m7a_22abab_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_9 :
    m7a_22abab_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_10 :
    m7a_22abab_odBoxOk 2
      ⟨218, 219, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_11 :
    m7a_22abab_odBoxOk 2
      ⟨438, 439, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_12 :
    m7a_22abab_odBoxOk 2
      ⟨439, 440, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_13 :
    m7a_22abab_odBoxOk 2
      ⟨440, 441, 128, 45, 19, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_14 :
    m7a_22abab_odBoxOk 2
      ⟨441, 442, 128, 45, 18, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_15 :
    m7a_22abab_odBoxOk 2
      ⟨884, 885, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_16 :
    m7a_22abab_odBoxOk 2
      ⟨885, 886, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_17 :
    m7a_22abab_odBoxOk 2
      ⟨886, 887, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_18 :
    m7a_22abab_odBoxOk 2
      ⟨887, 889, 256, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_19 :
    m7a_22abab_odBoxOk 2
      ⟨889, 891, 256, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_20 :
    m7a_22abab_odBoxOk 2
      ⟨891, 893, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_21 :
    m7a_22abab_odBoxOk 2
      ⟨893, 897, 256, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_22 :
    m7a_22abab_odBoxOk 2
      ⟨897, 899, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_23 :
    m7a_22abab_odBoxOk 2
      ⟨899, 901, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_24 :
    m7a_22abab_odBoxOk 2
      ⟨901, 903, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_25 :
    m7a_22abab_odBoxOk 2
      ⟨903, 907, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_26 :
    m7a_22abab_odBoxOk 2
      ⟨907, 911, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_27 :
    m7a_22abab_odBoxOk 2
      ⟨911, 915, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_28 :
    m7a_22abab_odBoxOk 2
      ⟨915, 919, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_29 :
    m7a_22abab_odBoxOk 2
      ⟨919, 923, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_30 :
    m7a_22abab_odBoxOk 2
      ⟨923, 927, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_31 :
    m7a_22abab_odBoxOk 2
      ⟨927, 931, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_32 :
    m7a_22abab_odBoxOk 2
      ⟨931, 935, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_33 :
    m7a_22abab_odBoxOk 2
      ⟨935, 943, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_34 :
    m7a_22abab_odBoxOk 2
      ⟨943, 951, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_35 :
    m7a_22abab_odBoxOk 2
      ⟨951, 959, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_36 :
    m7a_22abab_odBoxOk 2
      ⟨959, 967, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_37 :
    m7a_22abab_odBoxOk 2
      ⟨967, 975, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_38 :
    m7a_22abab_odBoxOk 2
      ⟨975, 983, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_39 :
    m7a_22abab_odBoxOk 2
      ⟨983, 991, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_40 :
    m7a_22abab_odBoxOk 2
      ⟨991, 999, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_41 :
    m7a_22abab_odBoxOk 2
      ⟨999, 1007, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_42 :
    m7a_22abab_odBoxOk 2
      ⟨1007, 1015, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_43 :
    m7a_22abab_odBoxOk 2
      ⟨1015, 1023, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_44 :
    m7a_22abab_odBoxOk 2
      ⟨1023, 1031, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_45 :
    m7a_22abab_odBoxOk 2
      ⟨1031, 1039, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_46 :
    m7a_22abab_odBoxOk 2
      ⟨1039, 1047, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_47 :
    m7a_22abab_odBoxOk 2
      ⟨1047, 1055, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_48 :
    m7a_22abab_odBoxOk 2
      ⟨1055, 1063, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_49 :
    m7a_22abab_odBoxOk 2
      ⟨1063, 1071, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_50 :
    m7a_22abab_odBoxOk 2
      ⟨1071, 1079, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_51 :
    m7a_22abab_odBoxOk 2
      ⟨1079, 1087, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_52 :
    m7a_22abab_odBoxOk 2
      ⟨1087, 1095, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_53 :
    m7a_22abab_odBoxOk 2
      ⟨1095, 1103, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_54 :
    m7a_22abab_odBoxOk 2
      ⟨1103, 1111, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_55 :
    m7a_22abab_odBoxOk 2
      ⟨1111, 1119, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_56 :
    m7a_22abab_odBoxOk 2
      ⟨1119, 1127, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_57 :
    m7a_22abab_odBoxOk 2
      ⟨1127, 1135, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_58 :
    m7a_22abab_odBoxOk 2
      ⟨1135, 1143, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_59 :
    m7a_22abab_odBoxOk 2
      ⟨1143, 1151, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_60 :
    m7a_22abab_odBoxOk 2
      ⟨1151, 1159, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_61 :
    m7a_22abab_odBoxOk 2
      ⟨1159, 1167, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_62 :
    m7a_22abab_odBoxOk 2
      ⟨1167, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_63 :
    m7a_22abab_odBoxOk 2
      ⟨1183, 1199, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_64 :
    m7a_22abab_odBoxOk 2
      ⟨1199, 1215, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_65 :
    m7a_22abab_odBoxOk 2
      ⟨1215, 1231, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_66 :
    m7a_22abab_odBoxOk 2
      ⟨1231, 1247, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_67 :
    m7a_22abab_odBoxOk 2
      ⟨1247, 1263, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_68 :
    m7a_22abab_odBoxOk 2
      ⟨1263, 1279, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_69 :
    m7a_22abab_odBoxOk 2
      ⟨1279, 1295, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_70 :
    m7a_22abab_odBoxOk 2
      ⟨1295, 1311, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_71 :
    m7a_22abab_odBoxOk 2
      ⟨1311, 1327, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_72 :
    m7a_22abab_odBoxOk 2
      ⟨1327, 1359, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_73 :
    m7a_22abab_odBoxOk 2
      ⟨1359, 1391, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_74 :
    m7a_22abab_odBoxOk 2
      ⟨1391, 1423, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_75 :
    m7a_22abab_odBoxOk 2
      ⟨1423, 1455, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_76 :
    m7a_22abab_odBoxOk 2
      ⟨1455, 1487, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_77 :
    m7a_22abab_odBoxOk 2
      ⟨1487, 1519, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_78 :
    m7a_22abab_odBoxOk 2
      ⟨1519, 1551, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_79 :
    m7a_22abab_odBoxOk 2
      ⟨1551, 1583, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_80 :
    m7a_22abab_odBoxOk 2
      ⟨1583, 1615, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_81 :
    m7a_22abab_odBoxOk 2
      ⟨1615, 1647, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_82 :
    m7a_22abab_odBoxOk 2
      ⟨1647, 1711, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_83 :
    m7a_22abab_odBoxOk 2
      ⟨1711, 1775, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_84 :
    m7a_22abab_odBoxOk 2
      ⟨1775, 1839, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_85 :
    m7a_22abab_odBoxOk 2
      ⟨1839, 1903, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_86 :
    m7a_22abab_odBoxOk 2
      ⟨1903, 1967, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_87 :
    m7a_22abab_odBoxOk 2
      ⟨1967, 2031, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_88 :
    m7a_22abab_odBoxOk 2
      ⟨2031, 2095, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_89 :
    m7a_22abab_odBoxOk 2
      ⟨2095, 2159, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_90 :
    m7a_22abab_odBoxOk 2
      ⟨2159, 2223, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_91 :
    m7a_22abab_odBoxOk 2
      ⟨2223, 2287, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_92 :
    m7a_22abab_odBoxOk 2
      ⟨2287, 2351, 256, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_93 :
    m7a_22abab_odBoxOk 2
      ⟨2351, 2415, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_94 :
    m7a_22abab_odBoxOk 2
      ⟨2415, 2479, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_95 :
    m7a_22abab_odBoxOk 2
      ⟨2479, 2607, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_96 :
    m7a_22abab_odBoxOk 2
      ⟨2607, 2735, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_97 :
    m7a_22abab_odBoxOk 2
      ⟨2735, 2863, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_98 :
    m7a_22abab_odBoxOk 2
      ⟨2863, 2991, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_99 :
    m7a_22abab_odBoxOk 2
      ⟨2991, 3119, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_100 :
    m7a_22abab_odBoxOk 2
      ⟨3119, 3247, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_101 :
    m7a_22abab_odBoxOk 2
      ⟨3247, 3375, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_102 :
    m7a_22abab_odBoxOk 2
      ⟨3375, 3503, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_103 :
    m7a_22abab_odBoxOk 2
      ⟨3503, 3631, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_104 :
    m7a_22abab_odBoxOk 2
      ⟨3631, 3759, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_105 :
    m7a_22abab_odBoxOk 2
      ⟨3759, 3887, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_106 :
    m7a_22abab_odBoxOk 2
      ⟨3887, 4015, 256, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_107 :
    m7a_22abab_odBoxOk 2
      ⟨4015, 4143, 256, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_108 :
    m7a_22abab_odBoxOk 2
      ⟨4143, 4399, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_109 :
    m7a_22abab_odBoxOk 2
      ⟨4399, 4655, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_110 :
    m7a_22abab_odBoxOk 2
      ⟨4655, 4911, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_111 :
    m7a_22abab_odBoxOk 2
      ⟨4911, 5167, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_112 :
    m7a_22abab_odBoxOk 2
      ⟨5167, 5423, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_113 :
    m7a_22abab_odBoxOk 2
      ⟨5423, 5679, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_114 :
    m7a_22abab_odBoxOk 2
      ⟨5679, 5935, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_115 :
    m7a_22abab_odBoxOk 2
      ⟨5935, 6191, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_116 :
    m7a_22abab_odBoxOk 2
      ⟨6191, 6447, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_117 :
    m7a_22abab_odBoxOk 2
      ⟨6447, 6703, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_118 :
    m7a_22abab_odBoxOk 2
      ⟨6703, 6959, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_119 :
    m7a_22abab_odBoxOk 2
      ⟨6959, 7471, 256, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_120 :
    m7a_22abab_odBoxOk 2
      ⟨7471, 7983, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_121 :
    m7a_22abab_odBoxOk 2
      ⟨7983, 8495, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_122 :
    m7a_22abab_odBoxOk 2
      ⟨8495, 9007, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_123 :
    m7a_22abab_odBoxOk 2
      ⟨9007, 9519, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_124 :
    m7a_22abab_odBoxOk 2
      ⟨9519, 10031, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_125 :
    m7a_22abab_odBoxOk 2
      ⟨10031, 10543, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_126 :
    m7a_22abab_odBoxOk 2
      ⟨10543, 11055, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_127 :
    m7a_22abab_odBoxOk 2
      ⟨11055, 11567, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_128 :
    m7a_22abab_odBoxOk 2
      ⟨11567, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abab_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abab_pPos m7a_22abab_pNeg m7a_22abab_pPosCol m7a_22abab_pNegCol
      4117 4120 9760 9770 8000 2
      48 1
      1151 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abab_pPos m7a_22abab_pNeg m7a_22abab_pPosCol m7a_22abab_pNegCol
      4117 4120 9760 9770 8000 2
      48 1
      3 1 (m7a_22abab_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_59 <|
  hr
private theorem m7a_22abab_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abab_pPos m7a_22abab_pNeg m7a_22abab_pPosCol m7a_22abab_pNegCol
      4117 4120 9760 9770 8000 2
      48 1
      7471 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abab_pPos m7a_22abab_pNeg m7a_22abab_pPosCol m7a_22abab_pNegCol
      4117 4120 9760 9770 8000 2
      48 1
      1151 256 (m7a_22abab_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_119 <|
  hr
private theorem m7a_22abab_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abab_pPos m7a_22abab_pNeg m7a_22abab_pPosCol m7a_22abab_pNegCol
      4117 4120 9760 9770 8000 2
      48 1
      7471 256 m7a_22abab_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abab_od2_128 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_22abab_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abab_pPos m7a_22abab_pNeg m7a_22abab_pPosCol m7a_22abab_pNegCol
      4117 4120 9760 9770 8000 2
      48 1
      3 1 m7a_22abab_od2_boxes = true :=
  m7a_22abab_od2_ok_s0 <|
  m7a_22abab_od2_ok_s1 <|
  m7a_22abab_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
