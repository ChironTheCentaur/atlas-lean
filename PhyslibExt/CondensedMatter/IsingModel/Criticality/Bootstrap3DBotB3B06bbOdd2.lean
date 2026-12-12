/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B06bbCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.5184]x[1.3005,1.302]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3b_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_06bb_od2_0 :
    b3b_06bb_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_1 :
    b3b_06bb_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_2 :
    b3b_06bb_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_3 :
    b3b_06bb_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_4 :
    b3b_06bb_odBoxOk 2
      ⟨104, 105, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_5 :
    b3b_06bb_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_6 :
    b3b_06bb_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_7 :
    b3b_06bb_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_8 :
    b3b_06bb_odBoxOk 2
      ⟨108, 109, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_9 :
    b3b_06bb_odBoxOk 2
      ⟨218, 219, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_10 :
    b3b_06bb_odBoxOk 2
      ⟨219, 220, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_11 :
    b3b_06bb_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_12 :
    b3b_06bb_odBoxOk 2
      ⟨442, 443, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_13 :
    b3b_06bb_odBoxOk 2
      ⟨443, 444, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_14 :
    b3b_06bb_odBoxOk 2
      ⟨444, 445, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_15 :
    b3b_06bb_odBoxOk 2
      ⟨445, 446, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_16 :
    b3b_06bb_odBoxOk 2
      ⟨446, 447, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_17 :
    b3b_06bb_odBoxOk 2
      ⟨447, 448, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_18 :
    b3b_06bb_odBoxOk 2
      ⟨896, 897, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_19 :
    b3b_06bb_odBoxOk 2
      ⟨897, 899, 256, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_20 :
    b3b_06bb_odBoxOk 2
      ⟨899, 901, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_21 :
    b3b_06bb_odBoxOk 2
      ⟨901, 903, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_22 :
    b3b_06bb_odBoxOk 2
      ⟨903, 905, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_23 :
    b3b_06bb_odBoxOk 2
      ⟨905, 907, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_24 :
    b3b_06bb_odBoxOk 2
      ⟨907, 911, 256, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_25 :
    b3b_06bb_odBoxOk 2
      ⟨911, 915, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_26 :
    b3b_06bb_odBoxOk 2
      ⟨915, 919, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_27 :
    b3b_06bb_odBoxOk 2
      ⟨919, 923, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_28 :
    b3b_06bb_odBoxOk 2
      ⟨923, 927, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_29 :
    b3b_06bb_odBoxOk 2
      ⟨927, 931, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_30 :
    b3b_06bb_odBoxOk 2
      ⟨931, 935, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_31 :
    b3b_06bb_odBoxOk 2
      ⟨935, 939, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_32 :
    b3b_06bb_odBoxOk 2
      ⟨939, 947, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_33 :
    b3b_06bb_odBoxOk 2
      ⟨947, 955, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_34 :
    b3b_06bb_odBoxOk 2
      ⟨955, 963, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_35 :
    b3b_06bb_odBoxOk 2
      ⟨963, 971, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_36 :
    b3b_06bb_odBoxOk 2
      ⟨971, 979, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_37 :
    b3b_06bb_odBoxOk 2
      ⟨979, 987, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_38 :
    b3b_06bb_odBoxOk 2
      ⟨987, 995, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_39 :
    b3b_06bb_odBoxOk 2
      ⟨995, 1003, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_40 :
    b3b_06bb_odBoxOk 2
      ⟨1003, 1011, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_41 :
    b3b_06bb_odBoxOk 2
      ⟨1011, 1019, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_42 :
    b3b_06bb_odBoxOk 2
      ⟨1019, 1027, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_43 :
    b3b_06bb_odBoxOk 2
      ⟨1027, 1035, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_44 :
    b3b_06bb_odBoxOk 2
      ⟨1035, 1043, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_45 :
    b3b_06bb_odBoxOk 2
      ⟨1043, 1051, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_46 :
    b3b_06bb_odBoxOk 2
      ⟨1051, 1059, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_47 :
    b3b_06bb_odBoxOk 2
      ⟨1059, 1067, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_48 :
    b3b_06bb_odBoxOk 2
      ⟨1067, 1075, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_49 :
    b3b_06bb_odBoxOk 2
      ⟨1075, 1083, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_50 :
    b3b_06bb_odBoxOk 2
      ⟨1083, 1091, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_51 :
    b3b_06bb_odBoxOk 2
      ⟨1091, 1099, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_52 :
    b3b_06bb_odBoxOk 2
      ⟨1099, 1107, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_53 :
    b3b_06bb_odBoxOk 2
      ⟨1107, 1115, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_54 :
    b3b_06bb_odBoxOk 2
      ⟨1115, 1123, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_55 :
    b3b_06bb_odBoxOk 2
      ⟨1123, 1131, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_56 :
    b3b_06bb_odBoxOk 2
      ⟨1131, 1139, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_57 :
    b3b_06bb_odBoxOk 2
      ⟨1139, 1147, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_58 :
    b3b_06bb_odBoxOk 2
      ⟨1147, 1155, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_59 :
    b3b_06bb_odBoxOk 2
      ⟨1155, 1163, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_60 :
    b3b_06bb_odBoxOk 2
      ⟨1163, 1171, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_61 :
    b3b_06bb_odBoxOk 2
      ⟨1171, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_62 :
    b3b_06bb_odBoxOk 2
      ⟨1179, 1187, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_63 :
    b3b_06bb_odBoxOk 2
      ⟨1187, 1195, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_64 :
    b3b_06bb_odBoxOk 2
      ⟨1195, 1203, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_65 :
    b3b_06bb_odBoxOk 2
      ⟨1203, 1211, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_66 :
    b3b_06bb_odBoxOk 2
      ⟨1211, 1219, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_67 :
    b3b_06bb_odBoxOk 2
      ⟨1219, 1227, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_68 :
    b3b_06bb_odBoxOk 2
      ⟨1227, 1235, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_69 :
    b3b_06bb_odBoxOk 2
      ⟨1235, 1243, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_70 :
    b3b_06bb_odBoxOk 2
      ⟨1243, 1251, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_71 :
    b3b_06bb_odBoxOk 2
      ⟨1251, 1259, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_72 :
    b3b_06bb_odBoxOk 2
      ⟨1259, 1267, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_73 :
    b3b_06bb_odBoxOk 2
      ⟨1267, 1283, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_74 :
    b3b_06bb_odBoxOk 2
      ⟨1283, 1299, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_75 :
    b3b_06bb_odBoxOk 2
      ⟨1299, 1315, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_76 :
    b3b_06bb_odBoxOk 2
      ⟨1315, 1331, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_77 :
    b3b_06bb_odBoxOk 2
      ⟨1331, 1347, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_78 :
    b3b_06bb_odBoxOk 2
      ⟨1347, 1363, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_79 :
    b3b_06bb_odBoxOk 2
      ⟨1363, 1379, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_80 :
    b3b_06bb_odBoxOk 2
      ⟨1379, 1395, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_81 :
    b3b_06bb_odBoxOk 2
      ⟨1395, 1411, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_82 :
    b3b_06bb_odBoxOk 2
      ⟨1411, 1443, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_83 :
    b3b_06bb_odBoxOk 2
      ⟨1443, 1475, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_84 :
    b3b_06bb_odBoxOk 2
      ⟨1475, 1507, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_85 :
    b3b_06bb_odBoxOk 2
      ⟨1507, 1539, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_86 :
    b3b_06bb_odBoxOk 2
      ⟨1539, 1571, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_87 :
    b3b_06bb_odBoxOk 2
      ⟨1571, 1603, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_88 :
    b3b_06bb_odBoxOk 2
      ⟨1603, 1635, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_89 :
    b3b_06bb_odBoxOk 2
      ⟨1635, 1667, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_90 :
    b3b_06bb_odBoxOk 2
      ⟨1667, 1699, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_91 :
    b3b_06bb_odBoxOk 2
      ⟨1699, 1731, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_92 :
    b3b_06bb_odBoxOk 2
      ⟨1731, 1795, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_93 :
    b3b_06bb_odBoxOk 2
      ⟨1795, 1859, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_94 :
    b3b_06bb_odBoxOk 2
      ⟨1859, 1923, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_95 :
    b3b_06bb_odBoxOk 2
      ⟨1923, 1987, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_96 :
    b3b_06bb_odBoxOk 2
      ⟨1987, 2051, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_97 :
    b3b_06bb_odBoxOk 2
      ⟨2051, 2115, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_98 :
    b3b_06bb_odBoxOk 2
      ⟨2115, 2179, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_99 :
    b3b_06bb_odBoxOk 2
      ⟨2179, 2243, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_100 :
    b3b_06bb_odBoxOk 2
      ⟨2243, 2307, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_101 :
    b3b_06bb_odBoxOk 2
      ⟨2307, 2371, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_102 :
    b3b_06bb_odBoxOk 2
      ⟨2371, 2435, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_103 :
    b3b_06bb_odBoxOk 2
      ⟨2435, 2499, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_104 :
    b3b_06bb_odBoxOk 2
      ⟨2499, 2627, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_105 :
    b3b_06bb_odBoxOk 2
      ⟨2627, 2755, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_106 :
    b3b_06bb_odBoxOk 2
      ⟨2755, 2883, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_107 :
    b3b_06bb_odBoxOk 2
      ⟨2883, 3011, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_108 :
    b3b_06bb_odBoxOk 2
      ⟨3011, 3139, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_109 :
    b3b_06bb_odBoxOk 2
      ⟨3139, 3267, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_110 :
    b3b_06bb_odBoxOk 2
      ⟨3267, 3395, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_111 :
    b3b_06bb_odBoxOk 2
      ⟨3395, 3523, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_112 :
    b3b_06bb_odBoxOk 2
      ⟨3523, 3651, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_113 :
    b3b_06bb_odBoxOk 2
      ⟨3651, 3779, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_114 :
    b3b_06bb_odBoxOk 2
      ⟨3779, 3907, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_115 :
    b3b_06bb_odBoxOk 2
      ⟨3907, 4163, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_116 :
    b3b_06bb_odBoxOk 2
      ⟨4163, 4419, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_117 :
    b3b_06bb_odBoxOk 2
      ⟨4419, 4675, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_118 :
    b3b_06bb_odBoxOk 2
      ⟨4675, 4931, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_119 :
    b3b_06bb_odBoxOk 2
      ⟨4931, 5187, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_120 :
    b3b_06bb_odBoxOk 2
      ⟨5187, 5443, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_121 :
    b3b_06bb_odBoxOk 2
      ⟨5443, 5699, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_122 :
    b3b_06bb_odBoxOk 2
      ⟨5699, 5955, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_123 :
    b3b_06bb_odBoxOk 2
      ⟨5955, 6467, 256, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_124 :
    b3b_06bb_odBoxOk 2
      ⟨6467, 6979, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_125 :
    b3b_06bb_odBoxOk 2
      ⟨6979, 7491, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_126 :
    b3b_06bb_odBoxOk 2
      ⟨7491, 8003, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_127 :
    b3b_06bb_odBoxOk 2
      ⟨8003, 8515, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_128 :
    b3b_06bb_odBoxOk 2
      ⟨8515, 9027, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_129 :
    b3b_06bb_odBoxOk 2
      ⟨9027, 9539, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_130 :
    b3b_06bb_odBoxOk 2
      ⟨9539, 10051, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_131 :
    b3b_06bb_odBoxOk 2
      ⟨10051, 11075, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_132 :
    b3b_06bb_odBoxOk 2
      ⟨11075, 12099, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_133 :
    b3b_06bb_odBoxOk 2
      ⟨12099, 12288, 256, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_06bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_06bb_pPos b3b_06bb_pNeg b3b_06bb_pPosCol b3b_06bb_pNegCol
      5170 5184 13005 13020 10000 2
      48 1
      1163 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_06bb_pPos b3b_06bb_pNeg b3b_06bb_pPosCol b3b_06bb_pNegCol
      5170 5184 13005 13020 10000 2
      48 1
      3 1 (b3b_06bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_59 <|
  hr
private theorem b3b_06bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_06bb_pPos b3b_06bb_pNeg b3b_06bb_pPosCol b3b_06bb_pNegCol
      5170 5184 13005 13020 10000 2
      48 1
      5187 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_06bb_pPos b3b_06bb_pNeg b3b_06bb_pPosCol b3b_06bb_pNegCol
      5170 5184 13005 13020 10000 2
      48 1
      1163 256 (b3b_06bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_119 <|
  hr
private theorem b3b_06bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_06bb_pPos b3b_06bb_pNeg b3b_06bb_pPosCol b3b_06bb_pNegCol
      5170 5184 13005 13020 10000 2
      48 1
      5187 256 b3b_06bb_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_06bb_od2_133 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_06bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_06bb_pPos b3b_06bb_pNeg b3b_06bb_pPosCol b3b_06bb_pNegCol
      5170 5184 13005 13020 10000 2
      48 1
      3 1 b3b_06bb_od2_boxes = true :=
  b3b_06bb_od2_ok_s0 <|
  b3b_06bb_od2_ok_s1 <|
  b3b_06bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
