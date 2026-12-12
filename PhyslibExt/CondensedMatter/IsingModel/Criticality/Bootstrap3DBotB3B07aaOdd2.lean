/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07aaCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.5184]x[1.302,1.3035]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3b_07aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_07aa_od2_0 :
    b3b_07aa_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_1 :
    b3b_07aa_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_2 :
    b3b_07aa_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_3 :
    b3b_07aa_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_4 :
    b3b_07aa_odBoxOk 2
      ⟨104, 105, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_5 :
    b3b_07aa_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_6 :
    b3b_07aa_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_7 :
    b3b_07aa_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_8 :
    b3b_07aa_odBoxOk 2
      ⟨108, 109, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_9 :
    b3b_07aa_odBoxOk 2
      ⟨218, 219, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_10 :
    b3b_07aa_odBoxOk 2
      ⟨219, 220, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_11 :
    b3b_07aa_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_12 :
    b3b_07aa_odBoxOk 2
      ⟨442, 443, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_13 :
    b3b_07aa_odBoxOk 2
      ⟨443, 444, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_14 :
    b3b_07aa_odBoxOk 2
      ⟨444, 445, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_15 :
    b3b_07aa_odBoxOk 2
      ⟨445, 446, 128, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_16 :
    b3b_07aa_odBoxOk 2
      ⟨446, 447, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_17 :
    b3b_07aa_odBoxOk 2
      ⟨447, 448, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_18 :
    b3b_07aa_odBoxOk 2
      ⟨896, 897, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_19 :
    b3b_07aa_odBoxOk 2
      ⟨897, 899, 256, 45, 17, 2, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_20 :
    b3b_07aa_odBoxOk 2
      ⟨899, 901, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_21 :
    b3b_07aa_odBoxOk 2
      ⟨901, 903, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_22 :
    b3b_07aa_odBoxOk 2
      ⟨903, 905, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_23 :
    b3b_07aa_odBoxOk 2
      ⟨905, 907, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_24 :
    b3b_07aa_odBoxOk 2
      ⟨907, 909, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_25 :
    b3b_07aa_odBoxOk 2
      ⟨909, 913, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_26 :
    b3b_07aa_odBoxOk 2
      ⟨913, 917, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_27 :
    b3b_07aa_odBoxOk 2
      ⟨917, 921, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_28 :
    b3b_07aa_odBoxOk 2
      ⟨921, 925, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_29 :
    b3b_07aa_odBoxOk 2
      ⟨925, 929, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_30 :
    b3b_07aa_odBoxOk 2
      ⟨929, 933, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_31 :
    b3b_07aa_odBoxOk 2
      ⟨933, 937, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_32 :
    b3b_07aa_odBoxOk 2
      ⟨937, 945, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_33 :
    b3b_07aa_odBoxOk 2
      ⟨945, 953, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_34 :
    b3b_07aa_odBoxOk 2
      ⟨953, 961, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_35 :
    b3b_07aa_odBoxOk 2
      ⟨961, 969, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_36 :
    b3b_07aa_odBoxOk 2
      ⟨969, 977, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_37 :
    b3b_07aa_odBoxOk 2
      ⟨977, 985, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_38 :
    b3b_07aa_odBoxOk 2
      ⟨985, 993, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_39 :
    b3b_07aa_odBoxOk 2
      ⟨993, 1001, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_40 :
    b3b_07aa_odBoxOk 2
      ⟨1001, 1009, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_41 :
    b3b_07aa_odBoxOk 2
      ⟨1009, 1017, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_42 :
    b3b_07aa_odBoxOk 2
      ⟨1017, 1025, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_43 :
    b3b_07aa_odBoxOk 2
      ⟨1025, 1033, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_44 :
    b3b_07aa_odBoxOk 2
      ⟨1033, 1041, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_45 :
    b3b_07aa_odBoxOk 2
      ⟨1041, 1049, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_46 :
    b3b_07aa_odBoxOk 2
      ⟨1049, 1057, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_47 :
    b3b_07aa_odBoxOk 2
      ⟨1057, 1065, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_48 :
    b3b_07aa_odBoxOk 2
      ⟨1065, 1073, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_49 :
    b3b_07aa_odBoxOk 2
      ⟨1073, 1081, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_50 :
    b3b_07aa_odBoxOk 2
      ⟨1081, 1089, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_51 :
    b3b_07aa_odBoxOk 2
      ⟨1089, 1097, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_52 :
    b3b_07aa_odBoxOk 2
      ⟨1097, 1105, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_53 :
    b3b_07aa_odBoxOk 2
      ⟨1105, 1113, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_54 :
    b3b_07aa_odBoxOk 2
      ⟨1113, 1121, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_55 :
    b3b_07aa_odBoxOk 2
      ⟨1121, 1129, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_56 :
    b3b_07aa_odBoxOk 2
      ⟨1129, 1137, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_57 :
    b3b_07aa_odBoxOk 2
      ⟨1137, 1145, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_58 :
    b3b_07aa_odBoxOk 2
      ⟨1145, 1153, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_59 :
    b3b_07aa_odBoxOk 2
      ⟨1153, 1161, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_60 :
    b3b_07aa_odBoxOk 2
      ⟨1161, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_61 :
    b3b_07aa_odBoxOk 2
      ⟨1169, 1177, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_62 :
    b3b_07aa_odBoxOk 2
      ⟨1177, 1185, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_63 :
    b3b_07aa_odBoxOk 2
      ⟨1185, 1193, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_64 :
    b3b_07aa_odBoxOk 2
      ⟨1193, 1201, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_65 :
    b3b_07aa_odBoxOk 2
      ⟨1201, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_66 :
    b3b_07aa_odBoxOk 2
      ⟨1209, 1217, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_67 :
    b3b_07aa_odBoxOk 2
      ⟨1217, 1225, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_68 :
    b3b_07aa_odBoxOk 2
      ⟨1225, 1233, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_69 :
    b3b_07aa_odBoxOk 2
      ⟨1233, 1241, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_70 :
    b3b_07aa_odBoxOk 2
      ⟨1241, 1249, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_71 :
    b3b_07aa_odBoxOk 2
      ⟨1249, 1257, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_72 :
    b3b_07aa_odBoxOk 2
      ⟨1257, 1265, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_73 :
    b3b_07aa_odBoxOk 2
      ⟨1265, 1273, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_74 :
    b3b_07aa_odBoxOk 2
      ⟨1273, 1289, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_75 :
    b3b_07aa_odBoxOk 2
      ⟨1289, 1305, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_76 :
    b3b_07aa_odBoxOk 2
      ⟨1305, 1321, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_77 :
    b3b_07aa_odBoxOk 2
      ⟨1321, 1337, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_78 :
    b3b_07aa_odBoxOk 2
      ⟨1337, 1353, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_79 :
    b3b_07aa_odBoxOk 2
      ⟨1353, 1369, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_80 :
    b3b_07aa_odBoxOk 2
      ⟨1369, 1385, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_81 :
    b3b_07aa_odBoxOk 2
      ⟨1385, 1401, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_82 :
    b3b_07aa_odBoxOk 2
      ⟨1401, 1433, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_83 :
    b3b_07aa_odBoxOk 2
      ⟨1433, 1465, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_84 :
    b3b_07aa_odBoxOk 2
      ⟨1465, 1497, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_85 :
    b3b_07aa_odBoxOk 2
      ⟨1497, 1529, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_86 :
    b3b_07aa_odBoxOk 2
      ⟨1529, 1561, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_87 :
    b3b_07aa_odBoxOk 2
      ⟨1561, 1593, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_88 :
    b3b_07aa_odBoxOk 2
      ⟨1593, 1625, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_89 :
    b3b_07aa_odBoxOk 2
      ⟨1625, 1657, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_90 :
    b3b_07aa_odBoxOk 2
      ⟨1657, 1689, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_91 :
    b3b_07aa_odBoxOk 2
      ⟨1689, 1721, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_92 :
    b3b_07aa_odBoxOk 2
      ⟨1721, 1785, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_93 :
    b3b_07aa_odBoxOk 2
      ⟨1785, 1849, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_94 :
    b3b_07aa_odBoxOk 2
      ⟨1849, 1913, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_95 :
    b3b_07aa_odBoxOk 2
      ⟨1913, 1977, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_96 :
    b3b_07aa_odBoxOk 2
      ⟨1977, 2041, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_97 :
    b3b_07aa_odBoxOk 2
      ⟨2041, 2105, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_98 :
    b3b_07aa_odBoxOk 2
      ⟨2105, 2169, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_99 :
    b3b_07aa_odBoxOk 2
      ⟨2169, 2233, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_100 :
    b3b_07aa_odBoxOk 2
      ⟨2233, 2297, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_101 :
    b3b_07aa_odBoxOk 2
      ⟨2297, 2361, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_102 :
    b3b_07aa_odBoxOk 2
      ⟨2361, 2425, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_103 :
    b3b_07aa_odBoxOk 2
      ⟨2425, 2489, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_104 :
    b3b_07aa_odBoxOk 2
      ⟨2489, 2617, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_105 :
    b3b_07aa_odBoxOk 2
      ⟨2617, 2745, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_106 :
    b3b_07aa_odBoxOk 2
      ⟨2745, 2873, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_107 :
    b3b_07aa_odBoxOk 2
      ⟨2873, 3001, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_108 :
    b3b_07aa_odBoxOk 2
      ⟨3001, 3129, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_109 :
    b3b_07aa_odBoxOk 2
      ⟨3129, 3257, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_110 :
    b3b_07aa_odBoxOk 2
      ⟨3257, 3385, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_111 :
    b3b_07aa_odBoxOk 2
      ⟨3385, 3513, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_112 :
    b3b_07aa_odBoxOk 2
      ⟨3513, 3641, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_113 :
    b3b_07aa_odBoxOk 2
      ⟨3641, 3769, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_114 :
    b3b_07aa_odBoxOk 2
      ⟨3769, 3897, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_115 :
    b3b_07aa_odBoxOk 2
      ⟨3897, 4153, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_116 :
    b3b_07aa_odBoxOk 2
      ⟨4153, 4409, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_117 :
    b3b_07aa_odBoxOk 2
      ⟨4409, 4665, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_118 :
    b3b_07aa_odBoxOk 2
      ⟨4665, 4921, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_119 :
    b3b_07aa_odBoxOk 2
      ⟨4921, 5177, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_120 :
    b3b_07aa_odBoxOk 2
      ⟨5177, 5433, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_121 :
    b3b_07aa_odBoxOk 2
      ⟨5433, 5689, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_122 :
    b3b_07aa_odBoxOk 2
      ⟨5689, 5945, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_123 :
    b3b_07aa_odBoxOk 2
      ⟨5945, 6457, 256, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_124 :
    b3b_07aa_odBoxOk 2
      ⟨6457, 6969, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_125 :
    b3b_07aa_odBoxOk 2
      ⟨6969, 7481, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_126 :
    b3b_07aa_odBoxOk 2
      ⟨7481, 7993, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_127 :
    b3b_07aa_odBoxOk 2
      ⟨7993, 8505, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_128 :
    b3b_07aa_odBoxOk 2
      ⟨8505, 9017, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_129 :
    b3b_07aa_odBoxOk 2
      ⟨9017, 9529, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_130 :
    b3b_07aa_odBoxOk 2
      ⟨9529, 10041, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_131 :
    b3b_07aa_odBoxOk 2
      ⟨10041, 11065, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_132 :
    b3b_07aa_odBoxOk 2
      ⟨11065, 12089, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_133 :
    b3b_07aa_odBoxOk 2
      ⟨12089, 12288, 256, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07aa_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07aa_pPos b3b_07aa_pNeg b3b_07aa_pPosCol b3b_07aa_pNegCol
      5170 5184 13020 13035 10000 2
      48 1
      1161 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07aa_pPos b3b_07aa_pNeg b3b_07aa_pPosCol b3b_07aa_pNegCol
      5170 5184 13020 13035 10000 2
      48 1
      3 1 (b3b_07aa_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_59 <|
  hr
private theorem b3b_07aa_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07aa_pPos b3b_07aa_pNeg b3b_07aa_pPosCol b3b_07aa_pNegCol
      5170 5184 13020 13035 10000 2
      48 1
      5177 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07aa_pPos b3b_07aa_pNeg b3b_07aa_pPosCol b3b_07aa_pNegCol
      5170 5184 13020 13035 10000 2
      48 1
      1161 256 (b3b_07aa_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_119 <|
  hr
private theorem b3b_07aa_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07aa_pPos b3b_07aa_pNeg b3b_07aa_pPosCol b3b_07aa_pNegCol
      5170 5184 13020 13035 10000 2
      48 1
      5177 256 b3b_07aa_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07aa_od2_133 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_07aa_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07aa_pPos b3b_07aa_pNeg b3b_07aa_pPosCol b3b_07aa_pNegCol
      5170 5184 13020 13035 10000 2
      48 1
      3 1 b3b_07aa_od2_boxes = true :=
  b3b_07aa_od2_ok_s0 <|
  b3b_07aa_od2_ok_s1 <|
  b3b_07aa_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
