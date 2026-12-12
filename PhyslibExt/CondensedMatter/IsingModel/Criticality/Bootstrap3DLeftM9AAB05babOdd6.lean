/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB05babCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.517]x[1.367813,1.368594]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9aab_05bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_05bab_od6_0 :
    m9aab_05bab_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_1 :
    m9aab_05bab_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_2 :
    m9aab_05bab_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_3 :
    m9aab_05bab_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_4 :
    m9aab_05bab_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_5 :
    m9aab_05bab_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_6 :
    m9aab_05bab_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_7 :
    m9aab_05bab_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_8 :
    m9aab_05bab_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_9 :
    m9aab_05bab_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_10 :
    m9aab_05bab_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_11 :
    m9aab_05bab_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_12 :
    m9aab_05bab_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_13 :
    m9aab_05bab_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_14 :
    m9aab_05bab_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_15 :
    m9aab_05bab_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_16 :
    m9aab_05bab_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_17 :
    m9aab_05bab_odBoxOk 6
      ⟨489, 490, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_18 :
    m9aab_05bab_odBoxOk 6
      ⟨980, 981, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_19 :
    m9aab_05bab_odBoxOk 6
      ⟨981, 982, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_20 :
    m9aab_05bab_odBoxOk 6
      ⟨982, 983, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_21 :
    m9aab_05bab_odBoxOk 6
      ⟨983, 984, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_22 :
    m9aab_05bab_odBoxOk 6
      ⟨984, 985, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_23 :
    m9aab_05bab_odBoxOk 6
      ⟨985, 986, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_24 :
    m9aab_05bab_odBoxOk 6
      ⟨986, 987, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_25 :
    m9aab_05bab_odBoxOk 6
      ⟨987, 988, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_26 :
    m9aab_05bab_odBoxOk 6
      ⟨988, 989, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_27 :
    m9aab_05bab_odBoxOk 6
      ⟨989, 990, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_28 :
    m9aab_05bab_odBoxOk 6
      ⟨990, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_29 :
    m9aab_05bab_odBoxOk 6
      ⟨991, 993, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_30 :
    m9aab_05bab_odBoxOk 6
      ⟨993, 995, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_31 :
    m9aab_05bab_odBoxOk 6
      ⟨995, 997, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_32 :
    m9aab_05bab_odBoxOk 6
      ⟨997, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_33 :
    m9aab_05bab_odBoxOk 6
      ⟨999, 1001, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_34 :
    m9aab_05bab_odBoxOk 6
      ⟨1001, 1005, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_35 :
    m9aab_05bab_odBoxOk 6
      ⟨1005, 1009, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_36 :
    m9aab_05bab_odBoxOk 6
      ⟨1009, 1013, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_37 :
    m9aab_05bab_odBoxOk 6
      ⟨1013, 1017, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_38 :
    m9aab_05bab_odBoxOk 6
      ⟨1017, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_39 :
    m9aab_05bab_odBoxOk 6
      ⟨1021, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_40 :
    m9aab_05bab_odBoxOk 6
      ⟨1025, 1029, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_41 :
    m9aab_05bab_odBoxOk 6
      ⟨1029, 1033, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_42 :
    m9aab_05bab_odBoxOk 6
      ⟨1033, 1041, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_43 :
    m9aab_05bab_odBoxOk 6
      ⟨1041, 1049, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_44 :
    m9aab_05bab_odBoxOk 6
      ⟨1049, 1057, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_45 :
    m9aab_05bab_odBoxOk 6
      ⟨1057, 1065, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_46 :
    m9aab_05bab_odBoxOk 6
      ⟨1065, 1073, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_47 :
    m9aab_05bab_odBoxOk 6
      ⟨1073, 1081, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_48 :
    m9aab_05bab_odBoxOk 6
      ⟨1081, 1089, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_49 :
    m9aab_05bab_odBoxOk 6
      ⟨1089, 1097, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_50 :
    m9aab_05bab_odBoxOk 6
      ⟨1097, 1105, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_51 :
    m9aab_05bab_odBoxOk 6
      ⟨1105, 1113, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_52 :
    m9aab_05bab_odBoxOk 6
      ⟨1113, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_53 :
    m9aab_05bab_odBoxOk 6
      ⟨1121, 1129, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_54 :
    m9aab_05bab_odBoxOk 6
      ⟨1129, 1137, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_55 :
    m9aab_05bab_odBoxOk 6
      ⟨1137, 1145, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_56 :
    m9aab_05bab_odBoxOk 6
      ⟨1145, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_57 :
    m9aab_05bab_odBoxOk 6
      ⟨1153, 1161, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_58 :
    m9aab_05bab_odBoxOk 6
      ⟨1161, 1169, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_59 :
    m9aab_05bab_odBoxOk 6
      ⟨1169, 1177, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_60 :
    m9aab_05bab_odBoxOk 6
      ⟨1177, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_61 :
    m9aab_05bab_odBoxOk 6
      ⟨1185, 1193, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_62 :
    m9aab_05bab_odBoxOk 6
      ⟨1193, 1201, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_63 :
    m9aab_05bab_odBoxOk 6
      ⟨1201, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_64 :
    m9aab_05bab_odBoxOk 6
      ⟨1209, 1217, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_65 :
    m9aab_05bab_odBoxOk 6
      ⟨1217, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_66 :
    m9aab_05bab_odBoxOk 6
      ⟨1225, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_67 :
    m9aab_05bab_odBoxOk 6
      ⟨1233, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_68 :
    m9aab_05bab_odBoxOk 6
      ⟨1241, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_69 :
    m9aab_05bab_odBoxOk 6
      ⟨1249, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_70 :
    m9aab_05bab_odBoxOk 6
      ⟨1257, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_71 :
    m9aab_05bab_odBoxOk 6
      ⟨1265, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_72 :
    m9aab_05bab_odBoxOk 6
      ⟨1273, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_73 :
    m9aab_05bab_odBoxOk 6
      ⟨1281, 1289, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_74 :
    m9aab_05bab_odBoxOk 6
      ⟨1289, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_75 :
    m9aab_05bab_odBoxOk 6
      ⟨1297, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_76 :
    m9aab_05bab_odBoxOk 6
      ⟨1305, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_77 :
    m9aab_05bab_odBoxOk 6
      ⟨1313, 1321, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_78 :
    m9aab_05bab_odBoxOk 6
      ⟨1321, 1329, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_79 :
    m9aab_05bab_odBoxOk 6
      ⟨1329, 1337, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_80 :
    m9aab_05bab_odBoxOk 6
      ⟨1337, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_81 :
    m9aab_05bab_odBoxOk 6
      ⟨1345, 1353, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_82 :
    m9aab_05bab_odBoxOk 6
      ⟨1353, 1361, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_83 :
    m9aab_05bab_odBoxOk 6
      ⟨1361, 1369, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_84 :
    m9aab_05bab_odBoxOk 6
      ⟨1369, 1377, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_85 :
    m9aab_05bab_odBoxOk 6
      ⟨1377, 1385, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_86 :
    m9aab_05bab_odBoxOk 6
      ⟨1385, 1393, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_87 :
    m9aab_05bab_odBoxOk 6
      ⟨1393, 1401, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_88 :
    m9aab_05bab_odBoxOk 6
      ⟨1401, 1409, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_89 :
    m9aab_05bab_odBoxOk 6
      ⟨1409, 1417, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_90 :
    m9aab_05bab_odBoxOk 6
      ⟨1417, 1425, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_91 :
    m9aab_05bab_odBoxOk 6
      ⟨1425, 1433, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_92 :
    m9aab_05bab_odBoxOk 6
      ⟨1433, 1441, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_93 :
    m9aab_05bab_odBoxOk 6
      ⟨1441, 1449, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_94 :
    m9aab_05bab_odBoxOk 6
      ⟨1449, 1457, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_95 :
    m9aab_05bab_odBoxOk 6
      ⟨1457, 1465, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_96 :
    m9aab_05bab_odBoxOk 6
      ⟨1465, 1473, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_97 :
    m9aab_05bab_odBoxOk 6
      ⟨1473, 1481, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_98 :
    m9aab_05bab_odBoxOk 6
      ⟨1481, 1489, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_99 :
    m9aab_05bab_odBoxOk 6
      ⟨1489, 1497, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_100 :
    m9aab_05bab_odBoxOk 6
      ⟨1497, 1505, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_101 :
    m9aab_05bab_odBoxOk 6
      ⟨1505, 1513, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_102 :
    m9aab_05bab_odBoxOk 6
      ⟨1513, 1521, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_103 :
    m9aab_05bab_odBoxOk 6
      ⟨1521, 1529, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_104 :
    m9aab_05bab_odBoxOk 6
      ⟨1529, 1537, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_105 :
    m9aab_05bab_odBoxOk 6
      ⟨1537, 1545, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_106 :
    m9aab_05bab_odBoxOk 6
      ⟨1545, 1553, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_107 :
    m9aab_05bab_odBoxOk 6
      ⟨1553, 1561, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_108 :
    m9aab_05bab_odBoxOk 6
      ⟨1561, 1569, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_109 :
    m9aab_05bab_odBoxOk 6
      ⟨1569, 1577, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_110 :
    m9aab_05bab_odBoxOk 6
      ⟨1577, 1585, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_111 :
    m9aab_05bab_odBoxOk 6
      ⟨1585, 1593, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_112 :
    m9aab_05bab_odBoxOk 6
      ⟨1593, 1601, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_113 :
    m9aab_05bab_odBoxOk 6
      ⟨1601, 1609, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_114 :
    m9aab_05bab_odBoxOk 6
      ⟨1609, 1617, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_115 :
    m9aab_05bab_odBoxOk 6
      ⟨1617, 1625, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_116 :
    m9aab_05bab_odBoxOk 6
      ⟨1625, 1633, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_117 :
    m9aab_05bab_odBoxOk 6
      ⟨1633, 1649, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_118 :
    m9aab_05bab_odBoxOk 6
      ⟨1649, 1665, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_119 :
    m9aab_05bab_odBoxOk 6
      ⟨1665, 1681, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_120 :
    m9aab_05bab_odBoxOk 6
      ⟨1681, 1697, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_121 :
    m9aab_05bab_odBoxOk 6
      ⟨1697, 1713, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_122 :
    m9aab_05bab_odBoxOk 6
      ⟨1713, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_123 :
    m9aab_05bab_odBoxOk 6
      ⟨1729, 1745, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_124 :
    m9aab_05bab_odBoxOk 6
      ⟨1745, 1761, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_125 :
    m9aab_05bab_odBoxOk 6
      ⟨1761, 1777, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_126 :
    m9aab_05bab_odBoxOk 6
      ⟨1777, 1793, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_127 :
    m9aab_05bab_odBoxOk 6
      ⟨1793, 1809, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_128 :
    m9aab_05bab_odBoxOk 6
      ⟨1809, 1825, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_129 :
    m9aab_05bab_odBoxOk 6
      ⟨1825, 1841, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_130 :
    m9aab_05bab_odBoxOk 6
      ⟨1841, 1857, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_131 :
    m9aab_05bab_odBoxOk 6
      ⟨1857, 1889, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_132 :
    m9aab_05bab_odBoxOk 6
      ⟨1889, 1921, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_133 :
    m9aab_05bab_odBoxOk 6
      ⟨1921, 1953, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_134 :
    m9aab_05bab_odBoxOk 6
      ⟨1953, 1985, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_135 :
    m9aab_05bab_odBoxOk 6
      ⟨1985, 2017, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_136 :
    m9aab_05bab_odBoxOk 6
      ⟨2017, 2049, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_137 :
    m9aab_05bab_odBoxOk 6
      ⟨2049, 2081, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_138 :
    m9aab_05bab_odBoxOk 6
      ⟨2081, 2113, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_139 :
    m9aab_05bab_odBoxOk 6
      ⟨2113, 2145, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_140 :
    m9aab_05bab_odBoxOk 6
      ⟨2145, 2177, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_141 :
    m9aab_05bab_odBoxOk 6
      ⟨2177, 2209, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_142 :
    m9aab_05bab_odBoxOk 6
      ⟨2209, 2241, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_143 :
    m9aab_05bab_odBoxOk 6
      ⟨2241, 2273, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_144 :
    m9aab_05bab_odBoxOk 6
      ⟨2273, 2305, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_145 :
    m9aab_05bab_odBoxOk 6
      ⟨2305, 2337, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_146 :
    m9aab_05bab_odBoxOk 6
      ⟨2337, 2369, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_147 :
    m9aab_05bab_odBoxOk 6
      ⟨2369, 2433, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_148 :
    m9aab_05bab_odBoxOk 6
      ⟨2433, 2497, 128, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_149 :
    m9aab_05bab_odBoxOk 6
      ⟨2497, 2561, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_150 :
    m9aab_05bab_odBoxOk 6
      ⟨2561, 2625, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_151 :
    m9aab_05bab_odBoxOk 6
      ⟨2625, 2689, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_152 :
    m9aab_05bab_odBoxOk 6
      ⟨2689, 2753, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_153 :
    m9aab_05bab_odBoxOk 6
      ⟨2753, 2817, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_154 :
    m9aab_05bab_odBoxOk 6
      ⟨2817, 2881, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_155 :
    m9aab_05bab_odBoxOk 6
      ⟨2881, 2945, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_156 :
    m9aab_05bab_odBoxOk 6
      ⟨2945, 3009, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_157 :
    m9aab_05bab_odBoxOk 6
      ⟨3009, 3073, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_158 :
    m9aab_05bab_odBoxOk 6
      ⟨3073, 3137, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_159 :
    m9aab_05bab_odBoxOk 6
      ⟨3137, 3201, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_160 :
    m9aab_05bab_odBoxOk 6
      ⟨3201, 3265, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_161 :
    m9aab_05bab_odBoxOk 6
      ⟨3265, 3329, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_162 :
    m9aab_05bab_odBoxOk 6
      ⟨3329, 3393, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_163 :
    m9aab_05bab_odBoxOk 6
      ⟨3393, 3457, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_164 :
    m9aab_05bab_odBoxOk 6
      ⟨3457, 3585, 128, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_165 :
    m9aab_05bab_odBoxOk 6
      ⟨3585, 3713, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_166 :
    m9aab_05bab_odBoxOk 6
      ⟨3713, 3841, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_167 :
    m9aab_05bab_odBoxOk 6
      ⟨3841, 3969, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_168 :
    m9aab_05bab_odBoxOk 6
      ⟨3969, 4097, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_169 :
    m9aab_05bab_odBoxOk 6
      ⟨4097, 4225, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_170 :
    m9aab_05bab_odBoxOk 6
      ⟨4225, 4353, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_171 :
    m9aab_05bab_odBoxOk 6
      ⟨4353, 4481, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_172 :
    m9aab_05bab_odBoxOk 6
      ⟨4481, 4609, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_173 :
    m9aab_05bab_odBoxOk 6
      ⟨4609, 4737, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_174 :
    m9aab_05bab_odBoxOk 6
      ⟨4737, 4865, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_175 :
    m9aab_05bab_odBoxOk 6
      ⟨4865, 4993, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_176 :
    m9aab_05bab_odBoxOk 6
      ⟨4993, 5121, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_177 :
    m9aab_05bab_odBoxOk 6
      ⟨5121, 5249, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_178 :
    m9aab_05bab_odBoxOk 6
      ⟨5249, 5377, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_179 :
    m9aab_05bab_odBoxOk 6
      ⟨5377, 5505, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_180 :
    m9aab_05bab_odBoxOk 6
      ⟨5505, 5633, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_181 :
    m9aab_05bab_odBoxOk 6
      ⟨5633, 5761, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_182 :
    m9aab_05bab_odBoxOk 6
      ⟨5761, 6017, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_183 :
    m9aab_05bab_odBoxOk 6
      ⟨6017, 6144, 128, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 6
      48 1
      1177 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 6
      48 1
      7 1 (m9aab_05bab_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_59 <|
  hr
private theorem m9aab_05bab_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 6
      48 1
      1681 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 6
      48 1
      1177 128 (m9aab_05bab_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_119 <|
  hr
private theorem m9aab_05bab_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 6
      48 1
      5505 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 6
      48 1
      1681 128 (m9aab_05bab_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_179 <|
  hr
private theorem m9aab_05bab_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 6
      48 1
      5505 128 m9aab_05bab_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od6_183 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_05bab_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 6
      48 1
      7 1 m9aab_05bab_od6_boxes = true :=
  m9aab_05bab_od6_ok_s0 <|
  m9aab_05bab_od6_ok_s1 <|
  m9aab_05bab_od6_ok_s2 <|
  m9aab_05bab_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
