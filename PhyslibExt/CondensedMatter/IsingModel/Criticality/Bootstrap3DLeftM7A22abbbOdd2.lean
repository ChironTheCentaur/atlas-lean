/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbbCore

/-!
# Mixed Odd Chunk 2 for `[0.514625,0.515]x[1.22125,1.2225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_22abbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_22abbb_od2_0 :
    m7a_22abbb_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_1 :
    m7a_22abbb_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_2 :
    m7a_22abbb_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_3 :
    m7a_22abbb_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_4 :
    m7a_22abbb_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_5 :
    m7a_22abbb_odBoxOk 2
      ⟨105, 106, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_6 :
    m7a_22abbb_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_7 :
    m7a_22abbb_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_8 :
    m7a_22abbb_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_9 :
    m7a_22abbb_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_10 :
    m7a_22abbb_odBoxOk 2
      ⟨218, 219, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_11 :
    m7a_22abbb_odBoxOk 2
      ⟨438, 439, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_12 :
    m7a_22abbb_odBoxOk 2
      ⟨439, 440, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_13 :
    m7a_22abbb_odBoxOk 2
      ⟨440, 441, 128, 45, 19, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_14 :
    m7a_22abbb_odBoxOk 2
      ⟨882, 883, 256, 51, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_15 :
    m7a_22abbb_odBoxOk 2
      ⟨883, 884, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_16 :
    m7a_22abbb_odBoxOk 2
      ⟨884, 885, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_17 :
    m7a_22abbb_odBoxOk 2
      ⟨885, 886, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_18 :
    m7a_22abbb_odBoxOk 2
      ⟨886, 887, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_19 :
    m7a_22abbb_odBoxOk 2
      ⟨887, 889, 256, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_20 :
    m7a_22abbb_odBoxOk 2
      ⟨889, 891, 256, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_21 :
    m7a_22abbb_odBoxOk 2
      ⟨891, 893, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_22 :
    m7a_22abbb_odBoxOk 2
      ⟨893, 897, 256, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_23 :
    m7a_22abbb_odBoxOk 2
      ⟨897, 899, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_24 :
    m7a_22abbb_odBoxOk 2
      ⟨899, 901, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_25 :
    m7a_22abbb_odBoxOk 2
      ⟨901, 903, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_26 :
    m7a_22abbb_odBoxOk 2
      ⟨903, 907, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_27 :
    m7a_22abbb_odBoxOk 2
      ⟨907, 911, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_28 :
    m7a_22abbb_odBoxOk 2
      ⟨911, 915, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_29 :
    m7a_22abbb_odBoxOk 2
      ⟨915, 919, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_30 :
    m7a_22abbb_odBoxOk 2
      ⟨919, 923, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_31 :
    m7a_22abbb_odBoxOk 2
      ⟨923, 927, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_32 :
    m7a_22abbb_odBoxOk 2
      ⟨927, 931, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_33 :
    m7a_22abbb_odBoxOk 2
      ⟨931, 935, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_34 :
    m7a_22abbb_odBoxOk 2
      ⟨935, 943, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_35 :
    m7a_22abbb_odBoxOk 2
      ⟨943, 951, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_36 :
    m7a_22abbb_odBoxOk 2
      ⟨951, 959, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_37 :
    m7a_22abbb_odBoxOk 2
      ⟨959, 967, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_38 :
    m7a_22abbb_odBoxOk 2
      ⟨967, 975, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_39 :
    m7a_22abbb_odBoxOk 2
      ⟨975, 983, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_40 :
    m7a_22abbb_odBoxOk 2
      ⟨983, 991, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_41 :
    m7a_22abbb_odBoxOk 2
      ⟨991, 999, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_42 :
    m7a_22abbb_odBoxOk 2
      ⟨999, 1007, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_43 :
    m7a_22abbb_odBoxOk 2
      ⟨1007, 1015, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_44 :
    m7a_22abbb_odBoxOk 2
      ⟨1015, 1023, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_45 :
    m7a_22abbb_odBoxOk 2
      ⟨1023, 1031, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_46 :
    m7a_22abbb_odBoxOk 2
      ⟨1031, 1039, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_47 :
    m7a_22abbb_odBoxOk 2
      ⟨1039, 1047, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_48 :
    m7a_22abbb_odBoxOk 2
      ⟨1047, 1055, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_49 :
    m7a_22abbb_odBoxOk 2
      ⟨1055, 1063, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_50 :
    m7a_22abbb_odBoxOk 2
      ⟨1063, 1071, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_51 :
    m7a_22abbb_odBoxOk 2
      ⟨1071, 1079, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_52 :
    m7a_22abbb_odBoxOk 2
      ⟨1079, 1087, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_53 :
    m7a_22abbb_odBoxOk 2
      ⟨1087, 1095, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_54 :
    m7a_22abbb_odBoxOk 2
      ⟨1095, 1103, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_55 :
    m7a_22abbb_odBoxOk 2
      ⟨1103, 1111, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_56 :
    m7a_22abbb_odBoxOk 2
      ⟨1111, 1119, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_57 :
    m7a_22abbb_odBoxOk 2
      ⟨1119, 1127, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_58 :
    m7a_22abbb_odBoxOk 2
      ⟨1127, 1135, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_59 :
    m7a_22abbb_odBoxOk 2
      ⟨1135, 1143, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_60 :
    m7a_22abbb_odBoxOk 2
      ⟨1143, 1151, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_61 :
    m7a_22abbb_odBoxOk 2
      ⟨1151, 1159, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_62 :
    m7a_22abbb_odBoxOk 2
      ⟨1159, 1167, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_63 :
    m7a_22abbb_odBoxOk 2
      ⟨1167, 1175, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_64 :
    m7a_22abbb_odBoxOk 2
      ⟨1175, 1191, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_65 :
    m7a_22abbb_odBoxOk 2
      ⟨1191, 1207, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_66 :
    m7a_22abbb_odBoxOk 2
      ⟨1207, 1223, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_67 :
    m7a_22abbb_odBoxOk 2
      ⟨1223, 1239, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_68 :
    m7a_22abbb_odBoxOk 2
      ⟨1239, 1255, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_69 :
    m7a_22abbb_odBoxOk 2
      ⟨1255, 1271, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_70 :
    m7a_22abbb_odBoxOk 2
      ⟨1271, 1287, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_71 :
    m7a_22abbb_odBoxOk 2
      ⟨1287, 1303, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_72 :
    m7a_22abbb_odBoxOk 2
      ⟨1303, 1319, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_73 :
    m7a_22abbb_odBoxOk 2
      ⟨1319, 1335, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_74 :
    m7a_22abbb_odBoxOk 2
      ⟨1335, 1367, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_75 :
    m7a_22abbb_odBoxOk 2
      ⟨1367, 1399, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_76 :
    m7a_22abbb_odBoxOk 2
      ⟨1399, 1431, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_77 :
    m7a_22abbb_odBoxOk 2
      ⟨1431, 1463, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_78 :
    m7a_22abbb_odBoxOk 2
      ⟨1463, 1495, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_79 :
    m7a_22abbb_odBoxOk 2
      ⟨1495, 1527, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_80 :
    m7a_22abbb_odBoxOk 2
      ⟨1527, 1559, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_81 :
    m7a_22abbb_odBoxOk 2
      ⟨1559, 1591, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_82 :
    m7a_22abbb_odBoxOk 2
      ⟨1591, 1623, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_83 :
    m7a_22abbb_odBoxOk 2
      ⟨1623, 1687, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_84 :
    m7a_22abbb_odBoxOk 2
      ⟨1687, 1751, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_85 :
    m7a_22abbb_odBoxOk 2
      ⟨1751, 1815, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_86 :
    m7a_22abbb_odBoxOk 2
      ⟨1815, 1879, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_87 :
    m7a_22abbb_odBoxOk 2
      ⟨1879, 1943, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_88 :
    m7a_22abbb_odBoxOk 2
      ⟨1943, 2007, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_89 :
    m7a_22abbb_odBoxOk 2
      ⟨2007, 2071, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_90 :
    m7a_22abbb_odBoxOk 2
      ⟨2071, 2135, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_91 :
    m7a_22abbb_odBoxOk 2
      ⟨2135, 2199, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_92 :
    m7a_22abbb_odBoxOk 2
      ⟨2199, 2263, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_93 :
    m7a_22abbb_odBoxOk 2
      ⟨2263, 2327, 256, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_94 :
    m7a_22abbb_odBoxOk 2
      ⟨2327, 2391, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_95 :
    m7a_22abbb_odBoxOk 2
      ⟨2391, 2455, 256, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_96 :
    m7a_22abbb_odBoxOk 2
      ⟨2455, 2583, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_97 :
    m7a_22abbb_odBoxOk 2
      ⟨2583, 2711, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_98 :
    m7a_22abbb_odBoxOk 2
      ⟨2711, 2839, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_99 :
    m7a_22abbb_odBoxOk 2
      ⟨2839, 2967, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_100 :
    m7a_22abbb_odBoxOk 2
      ⟨2967, 3095, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_101 :
    m7a_22abbb_odBoxOk 2
      ⟨3095, 3223, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_102 :
    m7a_22abbb_odBoxOk 2
      ⟨3223, 3351, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_103 :
    m7a_22abbb_odBoxOk 2
      ⟨3351, 3479, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_104 :
    m7a_22abbb_odBoxOk 2
      ⟨3479, 3607, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_105 :
    m7a_22abbb_odBoxOk 2
      ⟨3607, 3735, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_106 :
    m7a_22abbb_odBoxOk 2
      ⟨3735, 3863, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_107 :
    m7a_22abbb_odBoxOk 2
      ⟨3863, 3991, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_108 :
    m7a_22abbb_odBoxOk 2
      ⟨3991, 4119, 256, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_109 :
    m7a_22abbb_odBoxOk 2
      ⟨4119, 4375, 256, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_110 :
    m7a_22abbb_odBoxOk 2
      ⟨4375, 4631, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_111 :
    m7a_22abbb_odBoxOk 2
      ⟨4631, 4887, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_112 :
    m7a_22abbb_odBoxOk 2
      ⟨4887, 5143, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_113 :
    m7a_22abbb_odBoxOk 2
      ⟨5143, 5399, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_114 :
    m7a_22abbb_odBoxOk 2
      ⟨5399, 5655, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_115 :
    m7a_22abbb_odBoxOk 2
      ⟨5655, 5911, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_116 :
    m7a_22abbb_odBoxOk 2
      ⟨5911, 6167, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_117 :
    m7a_22abbb_odBoxOk 2
      ⟨6167, 6423, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_118 :
    m7a_22abbb_odBoxOk 2
      ⟨6423, 6679, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_119 :
    m7a_22abbb_odBoxOk 2
      ⟨6679, 6935, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_120 :
    m7a_22abbb_odBoxOk 2
      ⟨6935, 7447, 256, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_121 :
    m7a_22abbb_odBoxOk 2
      ⟨7447, 7959, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_122 :
    m7a_22abbb_odBoxOk 2
      ⟨7959, 8471, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_123 :
    m7a_22abbb_odBoxOk 2
      ⟨8471, 8983, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_124 :
    m7a_22abbb_odBoxOk 2
      ⟨8983, 9495, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_125 :
    m7a_22abbb_odBoxOk 2
      ⟨9495, 10007, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_126 :
    m7a_22abbb_odBoxOk 2
      ⟨10007, 10519, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_127 :
    m7a_22abbb_odBoxOk 2
      ⟨10519, 11031, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_128 :
    m7a_22abbb_odBoxOk 2
      ⟨11031, 11543, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_129 :
    m7a_22abbb_odBoxOk 2
      ⟨11543, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_22abbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abbb_pPos m7a_22abbb_pNeg m7a_22abbb_pPosCol m7a_22abbb_pNegCol
      4117 4120 9770 9780 8000 2
      48 1
      1143 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abbb_pPos m7a_22abbb_pNeg m7a_22abbb_pPosCol m7a_22abbb_pNegCol
      4117 4120 9770 9780 8000 2
      48 1
      3 1 (m7a_22abbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_59 <|
  hr
private theorem m7a_22abbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abbb_pPos m7a_22abbb_pNeg m7a_22abbb_pPosCol m7a_22abbb_pNegCol
      4117 4120 9770 9780 8000 2
      48 1
      6935 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abbb_pPos m7a_22abbb_pNeg m7a_22abbb_pPosCol m7a_22abbb_pNegCol
      4117 4120 9770 9780 8000 2
      48 1
      1143 256 (m7a_22abbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_119 <|
  hr
private theorem m7a_22abbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abbb_pPos m7a_22abbb_pNeg m7a_22abbb_pPosCol m7a_22abbb_pNegCol
      4117 4120 9770 9780 8000 2
      48 1
      6935 256 m7a_22abbb_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_22abbb_od2_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_22abbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abbb_pPos m7a_22abbb_pNeg m7a_22abbb_pPosCol m7a_22abbb_pNegCol
      4117 4120 9770 9780 8000 2
      48 1
      3 1 m7a_22abbb_od2_boxes = true :=
  m7a_22abbb_od2_ok_s0 <|
  m7a_22abbb_od2_ok_s1 <|
  m7a_22abbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
