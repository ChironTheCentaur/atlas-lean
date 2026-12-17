/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400aaaCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5177]x[1.32,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b4_00aaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00aaa_od3_0 :
    b4_00aaa_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_1 :
    b4_00aaa_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_2 :
    b4_00aaa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_3 :
    b4_00aaa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_4 :
    b4_00aaa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_5 :
    b4_00aaa_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_6 :
    b4_00aaa_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_7 :
    b4_00aaa_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_8 :
    b4_00aaa_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_9 :
    b4_00aaa_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_10 :
    b4_00aaa_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_11 :
    b4_00aaa_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_12 :
    b4_00aaa_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_13 :
    b4_00aaa_odBoxOk 3
      ⟨277, 278, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_14 :
    b4_00aaa_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_15 :
    b4_00aaa_odBoxOk 3
      ⟨558, 559, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_16 :
    b4_00aaa_odBoxOk 3
      ⟨559, 560, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_17 :
    b4_00aaa_odBoxOk 3
      ⟨560, 561, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_18 :
    b4_00aaa_odBoxOk 3
      ⟨561, 562, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_19 :
    b4_00aaa_odBoxOk 3
      ⟨562, 563, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_20 :
    b4_00aaa_odBoxOk 3
      ⟨563, 564, 128, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_21 :
    b4_00aaa_odBoxOk 3
      ⟨1128, 1129, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_22 :
    b4_00aaa_odBoxOk 3
      ⟨1129, 1130, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_23 :
    b4_00aaa_odBoxOk 3
      ⟨1130, 1131, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_24 :
    b4_00aaa_odBoxOk 3
      ⟨1131, 1132, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_25 :
    b4_00aaa_odBoxOk 3
      ⟨1132, 1133, 256, 50, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_26 :
    b4_00aaa_odBoxOk 3
      ⟨1133, 1134, 256, 50, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_27 :
    b4_00aaa_odBoxOk 3
      ⟨1134, 1135, 256, 50, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_28 :
    b4_00aaa_odBoxOk 3
      ⟨1135, 1136, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_29 :
    b4_00aaa_odBoxOk 3
      ⟨1136, 1137, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_30 :
    b4_00aaa_odBoxOk 3
      ⟨1137, 1138, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_31 :
    b4_00aaa_odBoxOk 3
      ⟨1138, 1139, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_32 :
    b4_00aaa_odBoxOk 3
      ⟨1139, 1141, 256, 44, 18, 5, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_33 :
    b4_00aaa_odBoxOk 3
      ⟨1141, 1143, 256, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_34 :
    b4_00aaa_odBoxOk 3
      ⟨1143, 1145, 256, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_35 :
    b4_00aaa_odBoxOk 3
      ⟨1145, 1147, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_36 :
    b4_00aaa_odBoxOk 3
      ⟨1147, 1149, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_37 :
    b4_00aaa_odBoxOk 3
      ⟨1149, 1151, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_38 :
    b4_00aaa_odBoxOk 3
      ⟨1151, 1153, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_39 :
    b4_00aaa_odBoxOk 3
      ⟨1153, 1155, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_40 :
    b4_00aaa_odBoxOk 3
      ⟨1155, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_41 :
    b4_00aaa_odBoxOk 3
      ⟨1157, 1159, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_42 :
    b4_00aaa_odBoxOk 3
      ⟨1159, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_43 :
    b4_00aaa_odBoxOk 3
      ⟨1161, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_44 :
    b4_00aaa_odBoxOk 3
      ⟨1163, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_45 :
    b4_00aaa_odBoxOk 3
      ⟨1165, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_46 :
    b4_00aaa_odBoxOk 3
      ⟨1167, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_47 :
    b4_00aaa_odBoxOk 3
      ⟨1169, 1173, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_48 :
    b4_00aaa_odBoxOk 3
      ⟨1173, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_49 :
    b4_00aaa_odBoxOk 3
      ⟨1177, 1181, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_50 :
    b4_00aaa_odBoxOk 3
      ⟨1181, 1185, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_51 :
    b4_00aaa_odBoxOk 3
      ⟨1185, 1189, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_52 :
    b4_00aaa_odBoxOk 3
      ⟨1189, 1193, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_53 :
    b4_00aaa_odBoxOk 3
      ⟨1193, 1197, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_54 :
    b4_00aaa_odBoxOk 3
      ⟨1197, 1201, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_55 :
    b4_00aaa_odBoxOk 3
      ⟨1201, 1205, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_56 :
    b4_00aaa_odBoxOk 3
      ⟨1205, 1209, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_57 :
    b4_00aaa_odBoxOk 3
      ⟨1209, 1213, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_58 :
    b4_00aaa_odBoxOk 3
      ⟨1213, 1217, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_59 :
    b4_00aaa_odBoxOk 3
      ⟨1217, 1221, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_60 :
    b4_00aaa_odBoxOk 3
      ⟨1221, 1225, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_61 :
    b4_00aaa_odBoxOk 3
      ⟨1225, 1229, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_62 :
    b4_00aaa_odBoxOk 3
      ⟨1229, 1233, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_63 :
    b4_00aaa_odBoxOk 3
      ⟨1233, 1237, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_64 :
    b4_00aaa_odBoxOk 3
      ⟨1237, 1245, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_65 :
    b4_00aaa_odBoxOk 3
      ⟨1245, 1253, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_66 :
    b4_00aaa_odBoxOk 3
      ⟨1253, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_67 :
    b4_00aaa_odBoxOk 3
      ⟨1261, 1269, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_68 :
    b4_00aaa_odBoxOk 3
      ⟨1269, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_69 :
    b4_00aaa_odBoxOk 3
      ⟨1277, 1285, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_70 :
    b4_00aaa_odBoxOk 3
      ⟨1285, 1293, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_71 :
    b4_00aaa_odBoxOk 3
      ⟨1293, 1301, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_72 :
    b4_00aaa_odBoxOk 3
      ⟨1301, 1309, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_73 :
    b4_00aaa_odBoxOk 3
      ⟨1309, 1317, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_74 :
    b4_00aaa_odBoxOk 3
      ⟨1317, 1325, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_75 :
    b4_00aaa_odBoxOk 3
      ⟨1325, 1333, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_76 :
    b4_00aaa_odBoxOk 3
      ⟨1333, 1341, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_77 :
    b4_00aaa_odBoxOk 3
      ⟨1341, 1349, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_78 :
    b4_00aaa_odBoxOk 3
      ⟨1349, 1357, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_79 :
    b4_00aaa_odBoxOk 3
      ⟨1357, 1365, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_80 :
    b4_00aaa_odBoxOk 3
      ⟨1365, 1373, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_81 :
    b4_00aaa_odBoxOk 3
      ⟨1373, 1381, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_82 :
    b4_00aaa_odBoxOk 3
      ⟨1381, 1389, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_83 :
    b4_00aaa_odBoxOk 3
      ⟨1389, 1405, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_84 :
    b4_00aaa_odBoxOk 3
      ⟨1405, 1421, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_85 :
    b4_00aaa_odBoxOk 3
      ⟨1421, 1437, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_86 :
    b4_00aaa_odBoxOk 3
      ⟨1437, 1453, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_87 :
    b4_00aaa_odBoxOk 3
      ⟨1453, 1469, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_88 :
    b4_00aaa_odBoxOk 3
      ⟨1469, 1485, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_89 :
    b4_00aaa_odBoxOk 3
      ⟨1485, 1501, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_90 :
    b4_00aaa_odBoxOk 3
      ⟨1501, 1517, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_91 :
    b4_00aaa_odBoxOk 3
      ⟨1517, 1533, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_92 :
    b4_00aaa_odBoxOk 3
      ⟨1533, 1549, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_93 :
    b4_00aaa_odBoxOk 3
      ⟨1549, 1565, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_94 :
    b4_00aaa_odBoxOk 3
      ⟨1565, 1581, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_95 :
    b4_00aaa_odBoxOk 3
      ⟨1581, 1613, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_96 :
    b4_00aaa_odBoxOk 3
      ⟨1613, 1645, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_97 :
    b4_00aaa_odBoxOk 3
      ⟨1645, 1677, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_98 :
    b4_00aaa_odBoxOk 3
      ⟨1677, 1709, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_99 :
    b4_00aaa_odBoxOk 3
      ⟨1709, 1741, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_100 :
    b4_00aaa_odBoxOk 3
      ⟨1741, 1773, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_101 :
    b4_00aaa_odBoxOk 3
      ⟨1773, 1805, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_102 :
    b4_00aaa_odBoxOk 3
      ⟨1805, 1837, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_103 :
    b4_00aaa_odBoxOk 3
      ⟨1837, 1869, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_104 :
    b4_00aaa_odBoxOk 3
      ⟨1869, 1901, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_105 :
    b4_00aaa_odBoxOk 3
      ⟨1901, 1933, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_106 :
    b4_00aaa_odBoxOk 3
      ⟨1933, 1965, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_107 :
    b4_00aaa_odBoxOk 3
      ⟨1965, 1997, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_108 :
    b4_00aaa_odBoxOk 3
      ⟨1997, 2029, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_109 :
    b4_00aaa_odBoxOk 3
      ⟨2029, 2061, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_110 :
    b4_00aaa_odBoxOk 3
      ⟨2061, 2093, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_111 :
    b4_00aaa_odBoxOk 3
      ⟨2093, 2157, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_112 :
    b4_00aaa_odBoxOk 3
      ⟨2157, 2221, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_113 :
    b4_00aaa_odBoxOk 3
      ⟨2221, 2285, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_114 :
    b4_00aaa_odBoxOk 3
      ⟨2285, 2349, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_115 :
    b4_00aaa_odBoxOk 3
      ⟨2349, 2413, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_116 :
    b4_00aaa_odBoxOk 3
      ⟨2413, 2477, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_117 :
    b4_00aaa_odBoxOk 3
      ⟨2477, 2541, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_118 :
    b4_00aaa_odBoxOk 3
      ⟨2541, 2605, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_119 :
    b4_00aaa_odBoxOk 3
      ⟨2605, 2669, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_120 :
    b4_00aaa_odBoxOk 3
      ⟨2669, 2733, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_121 :
    b4_00aaa_odBoxOk 3
      ⟨2733, 2797, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_122 :
    b4_00aaa_odBoxOk 3
      ⟨2797, 2861, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_123 :
    b4_00aaa_odBoxOk 3
      ⟨2861, 2925, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_124 :
    b4_00aaa_odBoxOk 3
      ⟨2925, 2989, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_125 :
    b4_00aaa_odBoxOk 3
      ⟨2989, 3053, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_126 :
    b4_00aaa_odBoxOk 3
      ⟨3053, 3117, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_127 :
    b4_00aaa_odBoxOk 3
      ⟨3117, 3181, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_128 :
    b4_00aaa_odBoxOk 3
      ⟨3181, 3245, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_129 :
    b4_00aaa_odBoxOk 3
      ⟨3245, 3309, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_130 :
    b4_00aaa_odBoxOk 3
      ⟨3309, 3437, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_131 :
    b4_00aaa_odBoxOk 3
      ⟨3437, 3565, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_132 :
    b4_00aaa_odBoxOk 3
      ⟨3565, 3693, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_133 :
    b4_00aaa_odBoxOk 3
      ⟨3693, 3821, 256, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_134 :
    b4_00aaa_odBoxOk 3
      ⟨3821, 3949, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_135 :
    b4_00aaa_odBoxOk 3
      ⟨3949, 4077, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_136 :
    b4_00aaa_odBoxOk 3
      ⟨4077, 4205, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_137 :
    b4_00aaa_odBoxOk 3
      ⟨4205, 4333, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_138 :
    b4_00aaa_odBoxOk 3
      ⟨4333, 4461, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_139 :
    b4_00aaa_odBoxOk 3
      ⟨4461, 4589, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_140 :
    b4_00aaa_odBoxOk 3
      ⟨4589, 4717, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_141 :
    b4_00aaa_odBoxOk 3
      ⟨4717, 4973, 256, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_142 :
    b4_00aaa_odBoxOk 3
      ⟨4973, 5229, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_143 :
    b4_00aaa_odBoxOk 3
      ⟨5229, 5485, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_144 :
    b4_00aaa_odBoxOk 3
      ⟨5485, 5741, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_145 :
    b4_00aaa_odBoxOk 3
      ⟨5741, 5997, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_146 :
    b4_00aaa_odBoxOk 3
      ⟨5997, 6253, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_147 :
    b4_00aaa_odBoxOk 3
      ⟨6253, 6509, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_148 :
    b4_00aaa_odBoxOk 3
      ⟨6509, 6765, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_149 :
    b4_00aaa_odBoxOk 3
      ⟨6765, 7021, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_150 :
    b4_00aaa_odBoxOk 3
      ⟨7021, 7533, 256, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_151 :
    b4_00aaa_odBoxOk 3
      ⟨7533, 8045, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_152 :
    b4_00aaa_odBoxOk 3
      ⟨8045, 8557, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_153 :
    b4_00aaa_odBoxOk 3
      ⟨8557, 9069, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_154 :
    b4_00aaa_odBoxOk 3
      ⟨9069, 9581, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_155 :
    b4_00aaa_odBoxOk 3
      ⟨9581, 10093, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_156 :
    b4_00aaa_odBoxOk 3
      ⟨10093, 10605, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_157 :
    b4_00aaa_odBoxOk 3
      ⟨10605, 11117, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_158 :
    b4_00aaa_odBoxOk 3
      ⟨11117, 11629, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_159 :
    b4_00aaa_odBoxOk 3
      ⟨11629, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00aaa_pPos b4_00aaa_pNeg b4_00aaa_pPosCol b4_00aaa_pNegCol
      10340 10354 26400 26425 20000 3
      48 1
      1221 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00aaa_pPos b4_00aaa_pNeg b4_00aaa_pPosCol b4_00aaa_pNegCol
      10340 10354 26400 26425 20000 3
      48 1
      4 1 (b4_00aaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_59 <|
  hr
private theorem b4_00aaa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00aaa_pPos b4_00aaa_pNeg b4_00aaa_pPosCol b4_00aaa_pNegCol
      10340 10354 26400 26425 20000 3
      48 1
      2669 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00aaa_pPos b4_00aaa_pNeg b4_00aaa_pPosCol b4_00aaa_pNegCol
      10340 10354 26400 26425 20000 3
      48 1
      1221 256 (b4_00aaa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_119 <|
  hr
private theorem b4_00aaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00aaa_pPos b4_00aaa_pNeg b4_00aaa_pPosCol b4_00aaa_pNegCol
      10340 10354 26400 26425 20000 3
      48 1
      2669 256 b4_00aaa_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aaa_od3_159 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00aaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00aaa_pPos b4_00aaa_pNeg b4_00aaa_pPosCol b4_00aaa_pNegCol
      10340 10354 26400 26425 20000 3
      48 1
      4 1 b4_00aaa_od3_boxes = true :=
  b4_00aaa_od3_ok_s0 <|
  b4_00aaa_od3_ok_s1 <|
  b4_00aaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
