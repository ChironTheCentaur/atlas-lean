/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A30abbCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.26125,1.2625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_30abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_30abb_od2_0 :
    m7a_30abb_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_1 :
    m7a_30abb_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_2 :
    m7a_30abb_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_3 :
    m7a_30abb_odBoxOk 2
      ⟨51, 52, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_4 :
    m7a_30abb_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_5 :
    m7a_30abb_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_6 :
    m7a_30abb_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_7 :
    m7a_30abb_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_8 :
    m7a_30abb_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_9 :
    m7a_30abb_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_10 :
    m7a_30abb_odBoxOk 2
      ⟨218, 219, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_11 :
    m7a_30abb_odBoxOk 2
      ⟨438, 439, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_12 :
    m7a_30abb_odBoxOk 2
      ⟨439, 440, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_13 :
    m7a_30abb_odBoxOk 2
      ⟨440, 441, 128, 45, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_14 :
    m7a_30abb_odBoxOk 2
      ⟨441, 442, 128, 45, 18, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_15 :
    m7a_30abb_odBoxOk 2
      ⟨884, 885, 256, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_16 :
    m7a_30abb_odBoxOk 2
      ⟨885, 886, 256, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_17 :
    m7a_30abb_odBoxOk 2
      ⟨886, 887, 256, 51, 18, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_18 :
    m7a_30abb_odBoxOk 2
      ⟨887, 888, 256, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_19 :
    m7a_30abb_odBoxOk 2
      ⟨888, 889, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_20 :
    m7a_30abb_odBoxOk 2
      ⟨889, 891, 256, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_21 :
    m7a_30abb_odBoxOk 2
      ⟨891, 893, 256, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_22 :
    m7a_30abb_odBoxOk 2
      ⟨893, 895, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_23 :
    m7a_30abb_odBoxOk 2
      ⟨895, 899, 256, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_24 :
    m7a_30abb_odBoxOk 2
      ⟨899, 901, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_25 :
    m7a_30abb_odBoxOk 2
      ⟨901, 903, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_26 :
    m7a_30abb_odBoxOk 2
      ⟨903, 905, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_27 :
    m7a_30abb_odBoxOk 2
      ⟨905, 909, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_28 :
    m7a_30abb_odBoxOk 2
      ⟨909, 913, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_29 :
    m7a_30abb_odBoxOk 2
      ⟨913, 917, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_30 :
    m7a_30abb_odBoxOk 2
      ⟨917, 921, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_31 :
    m7a_30abb_odBoxOk 2
      ⟨921, 925, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_32 :
    m7a_30abb_odBoxOk 2
      ⟨925, 929, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_33 :
    m7a_30abb_odBoxOk 2
      ⟨929, 933, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_34 :
    m7a_30abb_odBoxOk 2
      ⟨933, 937, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_35 :
    m7a_30abb_odBoxOk 2
      ⟨937, 945, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_36 :
    m7a_30abb_odBoxOk 2
      ⟨945, 953, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_37 :
    m7a_30abb_odBoxOk 2
      ⟨953, 961, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_38 :
    m7a_30abb_odBoxOk 2
      ⟨961, 969, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_39 :
    m7a_30abb_odBoxOk 2
      ⟨969, 977, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_40 :
    m7a_30abb_odBoxOk 2
      ⟨977, 985, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_41 :
    m7a_30abb_odBoxOk 2
      ⟨985, 993, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_42 :
    m7a_30abb_odBoxOk 2
      ⟨993, 1001, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_43 :
    m7a_30abb_odBoxOk 2
      ⟨1001, 1009, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_44 :
    m7a_30abb_odBoxOk 2
      ⟨1009, 1017, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_45 :
    m7a_30abb_odBoxOk 2
      ⟨1017, 1025, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_46 :
    m7a_30abb_odBoxOk 2
      ⟨1025, 1033, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_47 :
    m7a_30abb_odBoxOk 2
      ⟨1033, 1041, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_48 :
    m7a_30abb_odBoxOk 2
      ⟨1041, 1049, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_49 :
    m7a_30abb_odBoxOk 2
      ⟨1049, 1057, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_50 :
    m7a_30abb_odBoxOk 2
      ⟨1057, 1065, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_51 :
    m7a_30abb_odBoxOk 2
      ⟨1065, 1073, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_52 :
    m7a_30abb_odBoxOk 2
      ⟨1073, 1081, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_53 :
    m7a_30abb_odBoxOk 2
      ⟨1081, 1089, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_54 :
    m7a_30abb_odBoxOk 2
      ⟨1089, 1097, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_55 :
    m7a_30abb_odBoxOk 2
      ⟨1097, 1105, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_56 :
    m7a_30abb_odBoxOk 2
      ⟨1105, 1113, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_57 :
    m7a_30abb_odBoxOk 2
      ⟨1113, 1121, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_58 :
    m7a_30abb_odBoxOk 2
      ⟨1121, 1129, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_59 :
    m7a_30abb_odBoxOk 2
      ⟨1129, 1137, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_60 :
    m7a_30abb_odBoxOk 2
      ⟨1137, 1145, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_61 :
    m7a_30abb_odBoxOk 2
      ⟨1145, 1153, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_62 :
    m7a_30abb_odBoxOk 2
      ⟨1153, 1161, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_63 :
    m7a_30abb_odBoxOk 2
      ⟨1161, 1169, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_64 :
    m7a_30abb_odBoxOk 2
      ⟨1169, 1177, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_65 :
    m7a_30abb_odBoxOk 2
      ⟨1177, 1185, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_66 :
    m7a_30abb_odBoxOk 2
      ⟨1185, 1193, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_67 :
    m7a_30abb_odBoxOk 2
      ⟨1193, 1201, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_68 :
    m7a_30abb_odBoxOk 2
      ⟨1201, 1209, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_69 :
    m7a_30abb_odBoxOk 2
      ⟨1209, 1217, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_70 :
    m7a_30abb_odBoxOk 2
      ⟨1217, 1225, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_71 :
    m7a_30abb_odBoxOk 2
      ⟨1225, 1233, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_72 :
    m7a_30abb_odBoxOk 2
      ⟨1233, 1249, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_73 :
    m7a_30abb_odBoxOk 2
      ⟨1249, 1265, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_74 :
    m7a_30abb_odBoxOk 2
      ⟨1265, 1281, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_75 :
    m7a_30abb_odBoxOk 2
      ⟨1281, 1297, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_76 :
    m7a_30abb_odBoxOk 2
      ⟨1297, 1313, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_77 :
    m7a_30abb_odBoxOk 2
      ⟨1313, 1329, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_78 :
    m7a_30abb_odBoxOk 2
      ⟨1329, 1345, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_79 :
    m7a_30abb_odBoxOk 2
      ⟨1345, 1361, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_80 :
    m7a_30abb_odBoxOk 2
      ⟨1361, 1393, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_81 :
    m7a_30abb_odBoxOk 2
      ⟨1393, 1425, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_82 :
    m7a_30abb_odBoxOk 2
      ⟨1425, 1457, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_83 :
    m7a_30abb_odBoxOk 2
      ⟨1457, 1489, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_84 :
    m7a_30abb_odBoxOk 2
      ⟨1489, 1521, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_85 :
    m7a_30abb_odBoxOk 2
      ⟨1521, 1553, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_86 :
    m7a_30abb_odBoxOk 2
      ⟨1553, 1585, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_87 :
    m7a_30abb_odBoxOk 2
      ⟨1585, 1617, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_88 :
    m7a_30abb_odBoxOk 2
      ⟨1617, 1649, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_89 :
    m7a_30abb_odBoxOk 2
      ⟨1649, 1713, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_90 :
    m7a_30abb_odBoxOk 2
      ⟨1713, 1777, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_91 :
    m7a_30abb_odBoxOk 2
      ⟨1777, 1841, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_92 :
    m7a_30abb_odBoxOk 2
      ⟨1841, 1905, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_93 :
    m7a_30abb_odBoxOk 2
      ⟨1905, 1969, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_94 :
    m7a_30abb_odBoxOk 2
      ⟨1969, 2033, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_95 :
    m7a_30abb_odBoxOk 2
      ⟨2033, 2097, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_96 :
    m7a_30abb_odBoxOk 2
      ⟨2097, 2161, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_97 :
    m7a_30abb_odBoxOk 2
      ⟨2161, 2225, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_98 :
    m7a_30abb_odBoxOk 2
      ⟨2225, 2289, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_99 :
    m7a_30abb_odBoxOk 2
      ⟨2289, 2353, 256, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_100 :
    m7a_30abb_odBoxOk 2
      ⟨2353, 2417, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_101 :
    m7a_30abb_odBoxOk 2
      ⟨2417, 2481, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_102 :
    m7a_30abb_odBoxOk 2
      ⟨2481, 2545, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_103 :
    m7a_30abb_odBoxOk 2
      ⟨2545, 2673, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_104 :
    m7a_30abb_odBoxOk 2
      ⟨2673, 2801, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_105 :
    m7a_30abb_odBoxOk 2
      ⟨2801, 2929, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_106 :
    m7a_30abb_odBoxOk 2
      ⟨2929, 3057, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_107 :
    m7a_30abb_odBoxOk 2
      ⟨3057, 3185, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_108 :
    m7a_30abb_odBoxOk 2
      ⟨3185, 3313, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_109 :
    m7a_30abb_odBoxOk 2
      ⟨3313, 3441, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_110 :
    m7a_30abb_odBoxOk 2
      ⟨3441, 3569, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_111 :
    m7a_30abb_odBoxOk 2
      ⟨3569, 3697, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_112 :
    m7a_30abb_odBoxOk 2
      ⟨3697, 3825, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_113 :
    m7a_30abb_odBoxOk 2
      ⟨3825, 3953, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_114 :
    m7a_30abb_odBoxOk 2
      ⟨3953, 4081, 256, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_115 :
    m7a_30abb_odBoxOk 2
      ⟨4081, 4209, 256, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_116 :
    m7a_30abb_odBoxOk 2
      ⟨4209, 4465, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_117 :
    m7a_30abb_odBoxOk 2
      ⟨4465, 4721, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_118 :
    m7a_30abb_odBoxOk 2
      ⟨4721, 4977, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_119 :
    m7a_30abb_odBoxOk 2
      ⟨4977, 5233, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_120 :
    m7a_30abb_odBoxOk 2
      ⟨5233, 5489, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_121 :
    m7a_30abb_odBoxOk 2
      ⟨5489, 5745, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_122 :
    m7a_30abb_odBoxOk 2
      ⟨5745, 6001, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_123 :
    m7a_30abb_odBoxOk 2
      ⟨6001, 6257, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_124 :
    m7a_30abb_odBoxOk 2
      ⟨6257, 6513, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_125 :
    m7a_30abb_odBoxOk 2
      ⟨6513, 6769, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_126 :
    m7a_30abb_odBoxOk 2
      ⟨6769, 7025, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_127 :
    m7a_30abb_odBoxOk 2
      ⟨7025, 7537, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_128 :
    m7a_30abb_odBoxOk 2
      ⟨7537, 8049, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_129 :
    m7a_30abb_odBoxOk 2
      ⟨8049, 8561, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_130 :
    m7a_30abb_odBoxOk 2
      ⟨8561, 9073, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_131 :
    m7a_30abb_odBoxOk 2
      ⟨9073, 9585, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_132 :
    m7a_30abb_odBoxOk 2
      ⟨9585, 10097, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_133 :
    m7a_30abb_odBoxOk 2
      ⟨10097, 10609, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_134 :
    m7a_30abb_odBoxOk 2
      ⟨10609, 11121, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_135 :
    m7a_30abb_odBoxOk 2
      ⟨11121, 11633, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_136 :
    m7a_30abb_odBoxOk 2
      ⟨11633, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30abb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30abb_pPos m7a_30abb_pNeg m7a_30abb_pPosCol m7a_30abb_pNegCol
      2057 2060 5045 5050 4000 2
      48 1
      1137 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30abb_pPos m7a_30abb_pNeg m7a_30abb_pPosCol m7a_30abb_pNegCol
      2057 2060 5045 5050 4000 2
      48 1
      3 1 (m7a_30abb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_59 <|
  hr
private theorem m7a_30abb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30abb_pPos m7a_30abb_pNeg m7a_30abb_pPosCol m7a_30abb_pNegCol
      2057 2060 5045 5050 4000 2
      48 1
      5233 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30abb_pPos m7a_30abb_pNeg m7a_30abb_pPosCol m7a_30abb_pNegCol
      2057 2060 5045 5050 4000 2
      48 1
      1137 256 (m7a_30abb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_119 <|
  hr
private theorem m7a_30abb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30abb_pPos m7a_30abb_pNeg m7a_30abb_pPosCol m7a_30abb_pNegCol
      2057 2060 5045 5050 4000 2
      48 1
      5233 256 m7a_30abb_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30abb_od2_136 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_30abb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30abb_pPos m7a_30abb_pNeg m7a_30abb_pPosCol m7a_30abb_pNegCol
      2057 2060 5045 5050 4000 2
      48 1
      3 1 m7a_30abb_od2_boxes = true :=
  m7a_30abb_od2_ok_s0 <|
  m7a_30abb_od2_ok_s1 <|
  m7a_30abb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
