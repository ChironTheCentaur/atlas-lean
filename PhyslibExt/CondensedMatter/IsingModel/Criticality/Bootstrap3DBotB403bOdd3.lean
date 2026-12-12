/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB403bCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5184]x[1.3375,1.34]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b4_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_03b_od3_0 :
    b4_03b_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_1 :
    b4_03b_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_2 :
    b4_03b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_3 :
    b4_03b_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_4 :
    b4_03b_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_5 :
    b4_03b_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_6 :
    b4_03b_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_7 :
    b4_03b_odBoxOk 3
      ⟨270, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_8 :
    b4_03b_odBoxOk 3
      ⟨271, 272, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_9 :
    b4_03b_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_10 :
    b4_03b_odBoxOk 3
      ⟨273, 274, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_11 :
    b4_03b_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_12 :
    b4_03b_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_13 :
    b4_03b_odBoxOk 3
      ⟨276, 277, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_14 :
    b4_03b_odBoxOk 3
      ⟨277, 278, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_15 :
    b4_03b_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_16 :
    b4_03b_odBoxOk 3
      ⟨558, 559, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_17 :
    b4_03b_odBoxOk 3
      ⟨559, 560, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_18 :
    b4_03b_odBoxOk 3
      ⟨560, 561, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_19 :
    b4_03b_odBoxOk 3
      ⟨561, 562, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_20 :
    b4_03b_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_21 :
    b4_03b_odBoxOk 3
      ⟨563, 564, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_22 :
    b4_03b_odBoxOk 3
      ⟨564, 565, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_23 :
    b4_03b_odBoxOk 3
      ⟨565, 566, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_24 :
    b4_03b_odBoxOk 3
      ⟨566, 567, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_25 :
    b4_03b_odBoxOk 3
      ⟨567, 568, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_26 :
    b4_03b_odBoxOk 3
      ⟨568, 569, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_27 :
    b4_03b_odBoxOk 3
      ⟨569, 570, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_28 :
    b4_03b_odBoxOk 3
      ⟨570, 571, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_29 :
    b4_03b_odBoxOk 3
      ⟨571, 572, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_30 :
    b4_03b_odBoxOk 3
      ⟨572, 573, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_31 :
    b4_03b_odBoxOk 3
      ⟨573, 574, 128, 44, 15, 5, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_32 :
    b4_03b_odBoxOk 3
      ⟨574, 575, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_33 :
    b4_03b_odBoxOk 3
      ⟨575, 576, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_34 :
    b4_03b_odBoxOk 3
      ⟨1152, 1153, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_35 :
    b4_03b_odBoxOk 3
      ⟨1153, 1154, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_36 :
    b4_03b_odBoxOk 3
      ⟨1154, 1155, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_37 :
    b4_03b_odBoxOk 3
      ⟨1155, 1156, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_38 :
    b4_03b_odBoxOk 3
      ⟨1156, 1157, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_39 :
    b4_03b_odBoxOk 3
      ⟨1157, 1159, 256, 44, 17, 2, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_40 :
    b4_03b_odBoxOk 3
      ⟨1159, 1161, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_41 :
    b4_03b_odBoxOk 3
      ⟨1161, 1163, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_42 :
    b4_03b_odBoxOk 3
      ⟨1163, 1165, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_43 :
    b4_03b_odBoxOk 3
      ⟨1165, 1167, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_44 :
    b4_03b_odBoxOk 3
      ⟨1167, 1169, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_45 :
    b4_03b_odBoxOk 3
      ⟨1169, 1171, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_46 :
    b4_03b_odBoxOk 3
      ⟨1171, 1173, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_47 :
    b4_03b_odBoxOk 3
      ⟨1173, 1175, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_48 :
    b4_03b_odBoxOk 3
      ⟨1175, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_49 :
    b4_03b_odBoxOk 3
      ⟨1177, 1179, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_50 :
    b4_03b_odBoxOk 3
      ⟨1179, 1181, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_51 :
    b4_03b_odBoxOk 3
      ⟨1181, 1183, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_52 :
    b4_03b_odBoxOk 3
      ⟨1183, 1185, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_53 :
    b4_03b_odBoxOk 3
      ⟨1185, 1189, 256, 44, 16, 2, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_54 :
    b4_03b_odBoxOk 3
      ⟨1189, 1193, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_55 :
    b4_03b_odBoxOk 3
      ⟨1193, 1197, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_56 :
    b4_03b_odBoxOk 3
      ⟨1197, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_57 :
    b4_03b_odBoxOk 3
      ⟨1201, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_58 :
    b4_03b_odBoxOk 3
      ⟨1205, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_59 :
    b4_03b_odBoxOk 3
      ⟨1209, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_60 :
    b4_03b_odBoxOk 3
      ⟨1213, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_61 :
    b4_03b_odBoxOk 3
      ⟨1217, 1221, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_62 :
    b4_03b_odBoxOk 3
      ⟨1221, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_63 :
    b4_03b_odBoxOk 3
      ⟨1225, 1229, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_64 :
    b4_03b_odBoxOk 3
      ⟨1229, 1233, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_65 :
    b4_03b_odBoxOk 3
      ⟨1233, 1237, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_66 :
    b4_03b_odBoxOk 3
      ⟨1237, 1241, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_67 :
    b4_03b_odBoxOk 3
      ⟨1241, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_68 :
    b4_03b_odBoxOk 3
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_69 :
    b4_03b_odBoxOk 3
      ⟨1249, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_70 :
    b4_03b_odBoxOk 3
      ⟨1253, 1257, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_71 :
    b4_03b_odBoxOk 3
      ⟨1257, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_72 :
    b4_03b_odBoxOk 3
      ⟨1261, 1265, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_73 :
    b4_03b_odBoxOk 3
      ⟨1265, 1269, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_74 :
    b4_03b_odBoxOk 3
      ⟨1269, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_75 :
    b4_03b_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_76 :
    b4_03b_odBoxOk 3
      ⟨1277, 1281, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_77 :
    b4_03b_odBoxOk 3
      ⟨1281, 1285, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_78 :
    b4_03b_odBoxOk 3
      ⟨1285, 1289, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_79 :
    b4_03b_odBoxOk 3
      ⟨1289, 1293, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_80 :
    b4_03b_odBoxOk 3
      ⟨1293, 1297, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_81 :
    b4_03b_odBoxOk 3
      ⟨1297, 1301, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_82 :
    b4_03b_odBoxOk 3
      ⟨1301, 1305, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_83 :
    b4_03b_odBoxOk 3
      ⟨1305, 1313, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_84 :
    b4_03b_odBoxOk 3
      ⟨1313, 1321, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_85 :
    b4_03b_odBoxOk 3
      ⟨1321, 1329, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_86 :
    b4_03b_odBoxOk 3
      ⟨1329, 1337, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_87 :
    b4_03b_odBoxOk 3
      ⟨1337, 1345, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_88 :
    b4_03b_odBoxOk 3
      ⟨1345, 1353, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_89 :
    b4_03b_odBoxOk 3
      ⟨1353, 1361, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_90 :
    b4_03b_odBoxOk 3
      ⟨1361, 1369, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_91 :
    b4_03b_odBoxOk 3
      ⟨1369, 1377, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_92 :
    b4_03b_odBoxOk 3
      ⟨1377, 1385, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_93 :
    b4_03b_odBoxOk 3
      ⟨1385, 1393, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_94 :
    b4_03b_odBoxOk 3
      ⟨1393, 1401, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_95 :
    b4_03b_odBoxOk 3
      ⟨1401, 1409, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_96 :
    b4_03b_odBoxOk 3
      ⟨1409, 1425, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_97 :
    b4_03b_odBoxOk 3
      ⟨1425, 1441, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_98 :
    b4_03b_odBoxOk 3
      ⟨1441, 1457, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_99 :
    b4_03b_odBoxOk 3
      ⟨1457, 1473, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_100 :
    b4_03b_odBoxOk 3
      ⟨1473, 1489, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_101 :
    b4_03b_odBoxOk 3
      ⟨1489, 1505, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_102 :
    b4_03b_odBoxOk 3
      ⟨1505, 1521, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_103 :
    b4_03b_odBoxOk 3
      ⟨1521, 1537, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_104 :
    b4_03b_odBoxOk 3
      ⟨1537, 1553, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_105 :
    b4_03b_odBoxOk 3
      ⟨1553, 1569, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_106 :
    b4_03b_odBoxOk 3
      ⟨1569, 1585, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_107 :
    b4_03b_odBoxOk 3
      ⟨1585, 1601, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_108 :
    b4_03b_odBoxOk 3
      ⟨1601, 1633, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_109 :
    b4_03b_odBoxOk 3
      ⟨1633, 1665, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_110 :
    b4_03b_odBoxOk 3
      ⟨1665, 1697, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_111 :
    b4_03b_odBoxOk 3
      ⟨1697, 1729, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_112 :
    b4_03b_odBoxOk 3
      ⟨1729, 1761, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_113 :
    b4_03b_odBoxOk 3
      ⟨1761, 1793, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_114 :
    b4_03b_odBoxOk 3
      ⟨1793, 1825, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_115 :
    b4_03b_odBoxOk 3
      ⟨1825, 1857, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_116 :
    b4_03b_odBoxOk 3
      ⟨1857, 1889, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_117 :
    b4_03b_odBoxOk 3
      ⟨1889, 1921, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_118 :
    b4_03b_odBoxOk 3
      ⟨1921, 1953, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_119 :
    b4_03b_odBoxOk 3
      ⟨1953, 1985, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_120 :
    b4_03b_odBoxOk 3
      ⟨1985, 2017, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_121 :
    b4_03b_odBoxOk 3
      ⟨2017, 2049, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_122 :
    b4_03b_odBoxOk 3
      ⟨2049, 2081, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_123 :
    b4_03b_odBoxOk 3
      ⟨2081, 2113, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_124 :
    b4_03b_odBoxOk 3
      ⟨2113, 2177, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_125 :
    b4_03b_odBoxOk 3
      ⟨2177, 2241, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_126 :
    b4_03b_odBoxOk 3
      ⟨2241, 2305, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_127 :
    b4_03b_odBoxOk 3
      ⟨2305, 2369, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_128 :
    b4_03b_odBoxOk 3
      ⟨2369, 2433, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_129 :
    b4_03b_odBoxOk 3
      ⟨2433, 2497, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_130 :
    b4_03b_odBoxOk 3
      ⟨2497, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_131 :
    b4_03b_odBoxOk 3
      ⟨2561, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_132 :
    b4_03b_odBoxOk 3
      ⟨2625, 2689, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_133 :
    b4_03b_odBoxOk 3
      ⟨2689, 2753, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_134 :
    b4_03b_odBoxOk 3
      ⟨2753, 2817, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_135 :
    b4_03b_odBoxOk 3
      ⟨2817, 2881, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_136 :
    b4_03b_odBoxOk 3
      ⟨2881, 2945, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_137 :
    b4_03b_odBoxOk 3
      ⟨2945, 3009, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_138 :
    b4_03b_odBoxOk 3
      ⟨3009, 3073, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_139 :
    b4_03b_odBoxOk 3
      ⟨3073, 3137, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_140 :
    b4_03b_odBoxOk 3
      ⟨3137, 3201, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_141 :
    b4_03b_odBoxOk 3
      ⟨3201, 3265, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_142 :
    b4_03b_odBoxOk 3
      ⟨3265, 3329, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_143 :
    b4_03b_odBoxOk 3
      ⟨3329, 3457, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_144 :
    b4_03b_odBoxOk 3
      ⟨3457, 3585, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_145 :
    b4_03b_odBoxOk 3
      ⟨3585, 3713, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_146 :
    b4_03b_odBoxOk 3
      ⟨3713, 3841, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_147 :
    b4_03b_odBoxOk 3
      ⟨3841, 3969, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_148 :
    b4_03b_odBoxOk 3
      ⟨3969, 4097, 256, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_149 :
    b4_03b_odBoxOk 3
      ⟨4097, 4225, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_150 :
    b4_03b_odBoxOk 3
      ⟨4225, 4353, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_151 :
    b4_03b_odBoxOk 3
      ⟨4353, 4481, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_152 :
    b4_03b_odBoxOk 3
      ⟨4481, 4609, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_153 :
    b4_03b_odBoxOk 3
      ⟨4609, 4737, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_154 :
    b4_03b_odBoxOk 3
      ⟨4737, 4993, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_155 :
    b4_03b_odBoxOk 3
      ⟨4993, 5249, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_156 :
    b4_03b_odBoxOk 3
      ⟨5249, 5505, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_157 :
    b4_03b_odBoxOk 3
      ⟨5505, 5761, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_158 :
    b4_03b_odBoxOk 3
      ⟨5761, 6017, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_159 :
    b4_03b_odBoxOk 3
      ⟨6017, 6273, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_160 :
    b4_03b_odBoxOk 3
      ⟨6273, 6529, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_161 :
    b4_03b_odBoxOk 3
      ⟨6529, 6785, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_162 :
    b4_03b_odBoxOk 3
      ⟨6785, 7041, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_163 :
    b4_03b_odBoxOk 3
      ⟨7041, 7553, 256, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_164 :
    b4_03b_odBoxOk 3
      ⟨7553, 8065, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_165 :
    b4_03b_odBoxOk 3
      ⟨8065, 8577, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_166 :
    b4_03b_odBoxOk 3
      ⟨8577, 9089, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_167 :
    b4_03b_odBoxOk 3
      ⟨9089, 9601, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_168 :
    b4_03b_odBoxOk 3
      ⟨9601, 10113, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_169 :
    b4_03b_odBoxOk 3
      ⟨10113, 10625, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_170 :
    b4_03b_odBoxOk 3
      ⟨10625, 11137, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_171 :
    b4_03b_odBoxOk 3
      ⟨11137, 11649, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_172 :
    b4_03b_odBoxOk 3
      ⟨11649, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03b_pPos b4_03b_pNeg b4_03b_pPosCol b4_03b_pNegCol
      5170 5184 13375 13400 10000 3
      48 1
      1213 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03b_pPos b4_03b_pNeg b4_03b_pPosCol b4_03b_pNegCol
      5170 5184 13375 13400 10000 3
      48 1
      4 1 (b4_03b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_59 <|
  hr
private theorem b4_03b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03b_pPos b4_03b_pNeg b4_03b_pPosCol b4_03b_pNegCol
      5170 5184 13375 13400 10000 3
      48 1
      1985 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03b_pPos b4_03b_pNeg b4_03b_pPosCol b4_03b_pNegCol
      5170 5184 13375 13400 10000 3
      48 1
      1213 256 (b4_03b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_119 <|
  hr
private theorem b4_03b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03b_pPos b4_03b_pNeg b4_03b_pPosCol b4_03b_pNegCol
      5170 5184 13375 13400 10000 3
      48 1
      1985 256 b4_03b_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03b_od3_172 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_03b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03b_pPos b4_03b_pNeg b4_03b_pPosCol b4_03b_pNegCol
      5170 5184 13375 13400 10000 3
      48 1
      4 1 b4_03b_od3_boxes = true :=
  b4_03b_od3_ok_s0 <|
  b4_03b_od3_ok_s1 <|
  b4_03b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
