/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04babCore

/-!
# Mixed Odd Chunk 6 for `[0.518225,0.5184]x[1.3835,1.383969]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5bl_04bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04bab_od6_0 :
    b5bl_04bab_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_1 :
    b5bl_04bab_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_2 :
    b5bl_04bab_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_3 :
    b5bl_04bab_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_4 :
    b5bl_04bab_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_5 :
    b5bl_04bab_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_6 :
    b5bl_04bab_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_7 :
    b5bl_04bab_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_8 :
    b5bl_04bab_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_9 :
    b5bl_04bab_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_10 :
    b5bl_04bab_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_11 :
    b5bl_04bab_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_12 :
    b5bl_04bab_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_13 :
    b5bl_04bab_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_14 :
    b5bl_04bab_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_15 :
    b5bl_04bab_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_16 :
    b5bl_04bab_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_17 :
    b5bl_04bab_odBoxOk 6
      ⟨489, 490, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_18 :
    b5bl_04bab_odBoxOk 6
      ⟨980, 981, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_19 :
    b5bl_04bab_odBoxOk 6
      ⟨981, 982, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_20 :
    b5bl_04bab_odBoxOk 6
      ⟨982, 983, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_21 :
    b5bl_04bab_odBoxOk 6
      ⟨983, 984, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_22 :
    b5bl_04bab_odBoxOk 6
      ⟨984, 985, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_23 :
    b5bl_04bab_odBoxOk 6
      ⟨1970, 1971, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_24 :
    b5bl_04bab_odBoxOk 6
      ⟨1971, 1972, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_25 :
    b5bl_04bab_odBoxOk 6
      ⟨1972, 1973, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_26 :
    b5bl_04bab_odBoxOk 6
      ⟨1973, 1974, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_27 :
    b5bl_04bab_odBoxOk 6
      ⟨1974, 1975, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_28 :
    b5bl_04bab_odBoxOk 6
      ⟨1975, 1976, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_29 :
    b5bl_04bab_odBoxOk 6
      ⟨988, 989, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_30 :
    b5bl_04bab_odBoxOk 6
      ⟨989, 990, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_31 :
    b5bl_04bab_odBoxOk 6
      ⟨990, 991, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_32 :
    b5bl_04bab_odBoxOk 6
      ⟨991, 992, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_33 :
    b5bl_04bab_odBoxOk 6
      ⟨992, 993, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_34 :
    b5bl_04bab_odBoxOk 6
      ⟨993, 995, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_35 :
    b5bl_04bab_odBoxOk 6
      ⟨995, 997, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_36 :
    b5bl_04bab_odBoxOk 6
      ⟨997, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_37 :
    b5bl_04bab_odBoxOk 6
      ⟨999, 1001, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_38 :
    b5bl_04bab_odBoxOk 6
      ⟨1001, 1003, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_39 :
    b5bl_04bab_odBoxOk 6
      ⟨1003, 1005, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_40 :
    b5bl_04bab_odBoxOk 6
      ⟨1005, 1009, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_41 :
    b5bl_04bab_odBoxOk 6
      ⟨1009, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_42 :
    b5bl_04bab_odBoxOk 6
      ⟨1013, 1017, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_43 :
    b5bl_04bab_odBoxOk 6
      ⟨1017, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_44 :
    b5bl_04bab_odBoxOk 6
      ⟨1021, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_45 :
    b5bl_04bab_odBoxOk 6
      ⟨1025, 1029, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_46 :
    b5bl_04bab_odBoxOk 6
      ⟨1029, 1033, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_47 :
    b5bl_04bab_odBoxOk 6
      ⟨1033, 1037, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_48 :
    b5bl_04bab_odBoxOk 6
      ⟨1037, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_49 :
    b5bl_04bab_odBoxOk 6
      ⟨1041, 1049, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_50 :
    b5bl_04bab_odBoxOk 6
      ⟨1049, 1057, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_51 :
    b5bl_04bab_odBoxOk 6
      ⟨1057, 1065, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_52 :
    b5bl_04bab_odBoxOk 6
      ⟨1065, 1073, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_53 :
    b5bl_04bab_odBoxOk 6
      ⟨1073, 1081, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_54 :
    b5bl_04bab_odBoxOk 6
      ⟨1081, 1089, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_55 :
    b5bl_04bab_odBoxOk 6
      ⟨1089, 1097, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_56 :
    b5bl_04bab_odBoxOk 6
      ⟨1097, 1105, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_57 :
    b5bl_04bab_odBoxOk 6
      ⟨1105, 1113, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_58 :
    b5bl_04bab_odBoxOk 6
      ⟨1113, 1121, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_59 :
    b5bl_04bab_odBoxOk 6
      ⟨1121, 1129, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_60 :
    b5bl_04bab_odBoxOk 6
      ⟨1129, 1137, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_61 :
    b5bl_04bab_odBoxOk 6
      ⟨1137, 1145, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_62 :
    b5bl_04bab_odBoxOk 6
      ⟨1145, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_63 :
    b5bl_04bab_odBoxOk 6
      ⟨1153, 1161, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_64 :
    b5bl_04bab_odBoxOk 6
      ⟨1161, 1169, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_65 :
    b5bl_04bab_odBoxOk 6
      ⟨1169, 1177, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_66 :
    b5bl_04bab_odBoxOk 6
      ⟨1177, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_67 :
    b5bl_04bab_odBoxOk 6
      ⟨1185, 1193, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_68 :
    b5bl_04bab_odBoxOk 6
      ⟨1193, 1201, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_69 :
    b5bl_04bab_odBoxOk 6
      ⟨1201, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_70 :
    b5bl_04bab_odBoxOk 6
      ⟨1209, 1217, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_71 :
    b5bl_04bab_odBoxOk 6
      ⟨1217, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_72 :
    b5bl_04bab_odBoxOk 6
      ⟨1225, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_73 :
    b5bl_04bab_odBoxOk 6
      ⟨1233, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_74 :
    b5bl_04bab_odBoxOk 6
      ⟨1241, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_75 :
    b5bl_04bab_odBoxOk 6
      ⟨1249, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_76 :
    b5bl_04bab_odBoxOk 6
      ⟨1257, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_77 :
    b5bl_04bab_odBoxOk 6
      ⟨1265, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_78 :
    b5bl_04bab_odBoxOk 6
      ⟨1273, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_79 :
    b5bl_04bab_odBoxOk 6
      ⟨1281, 1289, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_80 :
    b5bl_04bab_odBoxOk 6
      ⟨1289, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_81 :
    b5bl_04bab_odBoxOk 6
      ⟨1297, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_82 :
    b5bl_04bab_odBoxOk 6
      ⟨1305, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_83 :
    b5bl_04bab_odBoxOk 6
      ⟨1313, 1321, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_84 :
    b5bl_04bab_odBoxOk 6
      ⟨1321, 1329, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_85 :
    b5bl_04bab_odBoxOk 6
      ⟨1329, 1337, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_86 :
    b5bl_04bab_odBoxOk 6
      ⟨1337, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_87 :
    b5bl_04bab_odBoxOk 6
      ⟨1345, 1353, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_88 :
    b5bl_04bab_odBoxOk 6
      ⟨1353, 1361, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_89 :
    b5bl_04bab_odBoxOk 6
      ⟨1361, 1369, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_90 :
    b5bl_04bab_odBoxOk 6
      ⟨1369, 1377, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_91 :
    b5bl_04bab_odBoxOk 6
      ⟨1377, 1385, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_92 :
    b5bl_04bab_odBoxOk 6
      ⟨1385, 1393, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_93 :
    b5bl_04bab_odBoxOk 6
      ⟨1393, 1401, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_94 :
    b5bl_04bab_odBoxOk 6
      ⟨1401, 1409, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_95 :
    b5bl_04bab_odBoxOk 6
      ⟨1409, 1417, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_96 :
    b5bl_04bab_odBoxOk 6
      ⟨1417, 1425, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_97 :
    b5bl_04bab_odBoxOk 6
      ⟨1425, 1433, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_98 :
    b5bl_04bab_odBoxOk 6
      ⟨1433, 1441, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_99 :
    b5bl_04bab_odBoxOk 6
      ⟨1441, 1449, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_100 :
    b5bl_04bab_odBoxOk 6
      ⟨1449, 1457, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_101 :
    b5bl_04bab_odBoxOk 6
      ⟨1457, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_102 :
    b5bl_04bab_odBoxOk 6
      ⟨1461, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_103 :
    b5bl_04bab_odBoxOk 6
      ⟨1465, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_104 :
    b5bl_04bab_odBoxOk 6
      ⟨1469, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_105 :
    b5bl_04bab_odBoxOk 6
      ⟨1473, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_106 :
    b5bl_04bab_odBoxOk 6
      ⟨1477, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_107 :
    b5bl_04bab_odBoxOk 6
      ⟨1481, 1485, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_108 :
    b5bl_04bab_odBoxOk 6
      ⟨1485, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_109 :
    b5bl_04bab_odBoxOk 6
      ⟨1489, 1493, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_110 :
    b5bl_04bab_odBoxOk 6
      ⟨1493, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_111 :
    b5bl_04bab_odBoxOk 6
      ⟨1497, 1505, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_112 :
    b5bl_04bab_odBoxOk 6
      ⟨1505, 1513, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_113 :
    b5bl_04bab_odBoxOk 6
      ⟨1513, 1521, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_114 :
    b5bl_04bab_odBoxOk 6
      ⟨1521, 1529, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_115 :
    b5bl_04bab_odBoxOk 6
      ⟨1529, 1537, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_116 :
    b5bl_04bab_odBoxOk 6
      ⟨1537, 1545, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_117 :
    b5bl_04bab_odBoxOk 6
      ⟨1545, 1553, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_118 :
    b5bl_04bab_odBoxOk 6
      ⟨1553, 1561, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_119 :
    b5bl_04bab_odBoxOk 6
      ⟨1561, 1569, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_120 :
    b5bl_04bab_odBoxOk 6
      ⟨1569, 1577, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_121 :
    b5bl_04bab_odBoxOk 6
      ⟨1577, 1585, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_122 :
    b5bl_04bab_odBoxOk 6
      ⟨1585, 1593, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_123 :
    b5bl_04bab_odBoxOk 6
      ⟨1593, 1601, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_124 :
    b5bl_04bab_odBoxOk 6
      ⟨1601, 1609, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_125 :
    b5bl_04bab_odBoxOk 6
      ⟨1609, 1617, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_126 :
    b5bl_04bab_odBoxOk 6
      ⟨1617, 1625, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_127 :
    b5bl_04bab_odBoxOk 6
      ⟨1625, 1633, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_128 :
    b5bl_04bab_odBoxOk 6
      ⟨1633, 1649, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_129 :
    b5bl_04bab_odBoxOk 6
      ⟨1649, 1665, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_130 :
    b5bl_04bab_odBoxOk 6
      ⟨1665, 1681, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_131 :
    b5bl_04bab_odBoxOk 6
      ⟨1681, 1697, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_132 :
    b5bl_04bab_odBoxOk 6
      ⟨1697, 1713, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_133 :
    b5bl_04bab_odBoxOk 6
      ⟨1713, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_134 :
    b5bl_04bab_odBoxOk 6
      ⟨1729, 1745, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_135 :
    b5bl_04bab_odBoxOk 6
      ⟨1745, 1761, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_136 :
    b5bl_04bab_odBoxOk 6
      ⟨1761, 1777, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_137 :
    b5bl_04bab_odBoxOk 6
      ⟨1777, 1793, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_138 :
    b5bl_04bab_odBoxOk 6
      ⟨1793, 1809, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_139 :
    b5bl_04bab_odBoxOk 6
      ⟨1809, 1825, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_140 :
    b5bl_04bab_odBoxOk 6
      ⟨1825, 1841, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_141 :
    b5bl_04bab_odBoxOk 6
      ⟨1841, 1857, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_142 :
    b5bl_04bab_odBoxOk 6
      ⟨1857, 1873, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_143 :
    b5bl_04bab_odBoxOk 6
      ⟨1873, 1905, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_144 :
    b5bl_04bab_odBoxOk 6
      ⟨1905, 1937, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_145 :
    b5bl_04bab_odBoxOk 6
      ⟨1937, 1969, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_146 :
    b5bl_04bab_odBoxOk 6
      ⟨1969, 2001, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_147 :
    b5bl_04bab_odBoxOk 6
      ⟨2001, 2033, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_148 :
    b5bl_04bab_odBoxOk 6
      ⟨2033, 2065, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_149 :
    b5bl_04bab_odBoxOk 6
      ⟨2065, 2097, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_150 :
    b5bl_04bab_odBoxOk 6
      ⟨2097, 2129, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_151 :
    b5bl_04bab_odBoxOk 6
      ⟨2129, 2161, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_152 :
    b5bl_04bab_odBoxOk 6
      ⟨2161, 2193, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_153 :
    b5bl_04bab_odBoxOk 6
      ⟨2193, 2225, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_154 :
    b5bl_04bab_odBoxOk 6
      ⟨2225, 2257, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_155 :
    b5bl_04bab_odBoxOk 6
      ⟨2257, 2289, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_156 :
    b5bl_04bab_odBoxOk 6
      ⟨2289, 2321, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_157 :
    b5bl_04bab_odBoxOk 6
      ⟨2321, 2353, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_158 :
    b5bl_04bab_odBoxOk 6
      ⟨2353, 2385, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_159 :
    b5bl_04bab_odBoxOk 6
      ⟨2385, 2449, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_160 :
    b5bl_04bab_odBoxOk 6
      ⟨2449, 2513, 128, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_161 :
    b5bl_04bab_odBoxOk 6
      ⟨2513, 2577, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_162 :
    b5bl_04bab_odBoxOk 6
      ⟨2577, 2641, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_163 :
    b5bl_04bab_odBoxOk 6
      ⟨2641, 2705, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_164 :
    b5bl_04bab_odBoxOk 6
      ⟨2705, 2769, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_165 :
    b5bl_04bab_odBoxOk 6
      ⟨2769, 2833, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_166 :
    b5bl_04bab_odBoxOk 6
      ⟨2833, 2897, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_167 :
    b5bl_04bab_odBoxOk 6
      ⟨2897, 2961, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_168 :
    b5bl_04bab_odBoxOk 6
      ⟨2961, 3025, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_169 :
    b5bl_04bab_odBoxOk 6
      ⟨3025, 3089, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_170 :
    b5bl_04bab_odBoxOk 6
      ⟨3089, 3153, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_171 :
    b5bl_04bab_odBoxOk 6
      ⟨3153, 3217, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_172 :
    b5bl_04bab_odBoxOk 6
      ⟨3217, 3281, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_173 :
    b5bl_04bab_odBoxOk 6
      ⟨3281, 3345, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_174 :
    b5bl_04bab_odBoxOk 6
      ⟨3345, 3409, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_175 :
    b5bl_04bab_odBoxOk 6
      ⟨3409, 3473, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_176 :
    b5bl_04bab_odBoxOk 6
      ⟨3473, 3601, 128, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_177 :
    b5bl_04bab_odBoxOk 6
      ⟨3601, 3729, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_178 :
    b5bl_04bab_odBoxOk 6
      ⟨3729, 3857, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_179 :
    b5bl_04bab_odBoxOk 6
      ⟨3857, 3985, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_180 :
    b5bl_04bab_odBoxOk 6
      ⟨3985, 4113, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_181 :
    b5bl_04bab_odBoxOk 6
      ⟨4113, 4241, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_182 :
    b5bl_04bab_odBoxOk 6
      ⟨4241, 4369, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_183 :
    b5bl_04bab_odBoxOk 6
      ⟨4369, 4497, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_184 :
    b5bl_04bab_odBoxOk 6
      ⟨4497, 4625, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_185 :
    b5bl_04bab_odBoxOk 6
      ⟨4625, 4753, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_186 :
    b5bl_04bab_odBoxOk 6
      ⟨4753, 4881, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_187 :
    b5bl_04bab_odBoxOk 6
      ⟨4881, 5009, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_188 :
    b5bl_04bab_odBoxOk 6
      ⟨5009, 5137, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_189 :
    b5bl_04bab_odBoxOk 6
      ⟨5137, 5265, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_190 :
    b5bl_04bab_odBoxOk 6
      ⟨5265, 5393, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_191 :
    b5bl_04bab_odBoxOk 6
      ⟨5393, 5521, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_192 :
    b5bl_04bab_odBoxOk 6
      ⟨5521, 5649, 128, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_193 :
    b5bl_04bab_odBoxOk 6
      ⟨5649, 5905, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_194 :
    b5bl_04bab_odBoxOk 6
      ⟨5905, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 6
      48 1
      1129 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 6
      48 1
      7 1 (b5bl_04bab_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_59 <|
  hr
private theorem b5bl_04bab_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 6
      48 1
      1569 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 6
      48 1
      1129 128 (b5bl_04bab_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_119 <|
  hr
private theorem b5bl_04bab_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 6
      48 1
      3985 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 6
      48 1
      1569 128 (b5bl_04bab_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_179 <|
  hr
private theorem b5bl_04bab_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 6
      48 1
      3985 128 b5bl_04bab_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od6_194 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_04bab_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 6
      48 1
      7 1 b5bl_04bab_od6_boxes = true :=
  b5bl_04bab_od6_ok_s0 <|
  b5bl_04bab_od6_ok_s1 <|
  b5bl_04bab_od6_ok_s2 <|
  b5bl_04bab_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
