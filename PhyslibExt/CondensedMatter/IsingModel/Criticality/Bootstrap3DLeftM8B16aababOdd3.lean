/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aababCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.517]x[1.28,1.280625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8b_16aabab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aabab_od3_0 :
    m8b_16aabab_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_1 :
    m8b_16aabab_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_2 :
    m8b_16aabab_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_3 :
    m8b_16aabab_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_4 :
    m8b_16aabab_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_5 :
    m8b_16aabab_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_6 :
    m8b_16aabab_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_7 :
    m8b_16aabab_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_8 :
    m8b_16aabab_odBoxOk 3
      ⟨136, 137, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_9 :
    m8b_16aabab_odBoxOk 3
      ⟨274, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_10 :
    m8b_16aabab_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_11 :
    m8b_16aabab_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_12 :
    m8b_16aabab_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_13 :
    m8b_16aabab_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_14 :
    m8b_16aabab_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_15 :
    m8b_16aabab_odBoxOk 3
      ⟨560, 561, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_16 :
    m8b_16aabab_odBoxOk 3
      ⟨561, 562, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_17 :
    m8b_16aabab_odBoxOk 3
      ⟨562, 563, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_18 :
    m8b_16aabab_odBoxOk 3
      ⟨563, 564, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_19 :
    m8b_16aabab_odBoxOk 3
      ⟨564, 565, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_20 :
    m8b_16aabab_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_21 :
    m8b_16aabab_odBoxOk 3
      ⟨566, 567, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_22 :
    m8b_16aabab_odBoxOk 3
      ⟨567, 568, 128, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_23 :
    m8b_16aabab_odBoxOk 3
      ⟨1136, 1137, 256, 50, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_24 :
    m8b_16aabab_odBoxOk 3
      ⟨1137, 1138, 256, 50, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_25 :
    m8b_16aabab_odBoxOk 3
      ⟨1138, 1139, 256, 50, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_26 :
    m8b_16aabab_odBoxOk 3
      ⟨1139, 1140, 256, 50, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_27 :
    m8b_16aabab_odBoxOk 3
      ⟨1140, 1141, 256, 50, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_28 :
    m8b_16aabab_odBoxOk 3
      ⟨1141, 1142, 256, 50, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_29 :
    m8b_16aabab_odBoxOk 3
      ⟨1142, 1143, 256, 50, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_30 :
    m8b_16aabab_odBoxOk 3
      ⟨1143, 1145, 256, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_31 :
    m8b_16aabab_odBoxOk 3
      ⟨1145, 1147, 256, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_32 :
    m8b_16aabab_odBoxOk 3
      ⟨1147, 1149, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_33 :
    m8b_16aabab_odBoxOk 3
      ⟨1149, 1151, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_34 :
    m8b_16aabab_odBoxOk 3
      ⟨1151, 1153, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_35 :
    m8b_16aabab_odBoxOk 3
      ⟨1153, 1155, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_36 :
    m8b_16aabab_odBoxOk 3
      ⟨1155, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_37 :
    m8b_16aabab_odBoxOk 3
      ⟨1157, 1159, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_38 :
    m8b_16aabab_odBoxOk 3
      ⟨1159, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_39 :
    m8b_16aabab_odBoxOk 3
      ⟨1161, 1163, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_40 :
    m8b_16aabab_odBoxOk 3
      ⟨1163, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_41 :
    m8b_16aabab_odBoxOk 3
      ⟨1165, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_42 :
    m8b_16aabab_odBoxOk 3
      ⟨1167, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_43 :
    m8b_16aabab_odBoxOk 3
      ⟨1169, 1173, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_44 :
    m8b_16aabab_odBoxOk 3
      ⟨1173, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_45 :
    m8b_16aabab_odBoxOk 3
      ⟨1177, 1181, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_46 :
    m8b_16aabab_odBoxOk 3
      ⟨1181, 1185, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_47 :
    m8b_16aabab_odBoxOk 3
      ⟨1185, 1189, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_48 :
    m8b_16aabab_odBoxOk 3
      ⟨1189, 1193, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_49 :
    m8b_16aabab_odBoxOk 3
      ⟨1193, 1197, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_50 :
    m8b_16aabab_odBoxOk 3
      ⟨1197, 1201, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_51 :
    m8b_16aabab_odBoxOk 3
      ⟨1201, 1205, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_52 :
    m8b_16aabab_odBoxOk 3
      ⟨1205, 1209, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_53 :
    m8b_16aabab_odBoxOk 3
      ⟨1209, 1213, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_54 :
    m8b_16aabab_odBoxOk 3
      ⟨1213, 1217, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_55 :
    m8b_16aabab_odBoxOk 3
      ⟨1217, 1221, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_56 :
    m8b_16aabab_odBoxOk 3
      ⟨1221, 1229, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_57 :
    m8b_16aabab_odBoxOk 3
      ⟨1229, 1237, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_58 :
    m8b_16aabab_odBoxOk 3
      ⟨1237, 1245, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_59 :
    m8b_16aabab_odBoxOk 3
      ⟨1245, 1253, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_60 :
    m8b_16aabab_odBoxOk 3
      ⟨1253, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_61 :
    m8b_16aabab_odBoxOk 3
      ⟨1261, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_62 :
    m8b_16aabab_odBoxOk 3
      ⟨1269, 1277, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_63 :
    m8b_16aabab_odBoxOk 3
      ⟨1277, 1285, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_64 :
    m8b_16aabab_odBoxOk 3
      ⟨1285, 1293, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_65 :
    m8b_16aabab_odBoxOk 3
      ⟨1293, 1301, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_66 :
    m8b_16aabab_odBoxOk 3
      ⟨1301, 1309, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_67 :
    m8b_16aabab_odBoxOk 3
      ⟨1309, 1317, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_68 :
    m8b_16aabab_odBoxOk 3
      ⟨1317, 1325, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_69 :
    m8b_16aabab_odBoxOk 3
      ⟨1325, 1333, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_70 :
    m8b_16aabab_odBoxOk 3
      ⟨1333, 1341, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_71 :
    m8b_16aabab_odBoxOk 3
      ⟨1341, 1349, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_72 :
    m8b_16aabab_odBoxOk 3
      ⟨1349, 1357, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_73 :
    m8b_16aabab_odBoxOk 3
      ⟨1357, 1373, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_74 :
    m8b_16aabab_odBoxOk 3
      ⟨1373, 1389, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_75 :
    m8b_16aabab_odBoxOk 3
      ⟨1389, 1405, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_76 :
    m8b_16aabab_odBoxOk 3
      ⟨1405, 1421, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_77 :
    m8b_16aabab_odBoxOk 3
      ⟨1421, 1437, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_78 :
    m8b_16aabab_odBoxOk 3
      ⟨1437, 1453, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_79 :
    m8b_16aabab_odBoxOk 3
      ⟨1453, 1469, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_80 :
    m8b_16aabab_odBoxOk 3
      ⟨1469, 1485, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_81 :
    m8b_16aabab_odBoxOk 3
      ⟨1485, 1501, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_82 :
    m8b_16aabab_odBoxOk 3
      ⟨1501, 1517, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_83 :
    m8b_16aabab_odBoxOk 3
      ⟨1517, 1533, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_84 :
    m8b_16aabab_odBoxOk 3
      ⟨1533, 1549, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_85 :
    m8b_16aabab_odBoxOk 3
      ⟨1549, 1565, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_86 :
    m8b_16aabab_odBoxOk 3
      ⟨1565, 1581, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_87 :
    m8b_16aabab_odBoxOk 3
      ⟨1581, 1597, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_88 :
    m8b_16aabab_odBoxOk 3
      ⟨1597, 1613, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_89 :
    m8b_16aabab_odBoxOk 3
      ⟨1613, 1629, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_90 :
    m8b_16aabab_odBoxOk 3
      ⟨1629, 1661, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_91 :
    m8b_16aabab_odBoxOk 3
      ⟨1661, 1693, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_92 :
    m8b_16aabab_odBoxOk 3
      ⟨1693, 1725, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_93 :
    m8b_16aabab_odBoxOk 3
      ⟨1725, 1757, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_94 :
    m8b_16aabab_odBoxOk 3
      ⟨1757, 1789, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_95 :
    m8b_16aabab_odBoxOk 3
      ⟨1789, 1821, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_96 :
    m8b_16aabab_odBoxOk 3
      ⟨1821, 1853, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_97 :
    m8b_16aabab_odBoxOk 3
      ⟨1853, 1885, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_98 :
    m8b_16aabab_odBoxOk 3
      ⟨1885, 1917, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_99 :
    m8b_16aabab_odBoxOk 3
      ⟨1917, 1949, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_100 :
    m8b_16aabab_odBoxOk 3
      ⟨1949, 1981, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_101 :
    m8b_16aabab_odBoxOk 3
      ⟨1981, 2013, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_102 :
    m8b_16aabab_odBoxOk 3
      ⟨2013, 2045, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_103 :
    m8b_16aabab_odBoxOk 3
      ⟨2045, 2077, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_104 :
    m8b_16aabab_odBoxOk 3
      ⟨2077, 2109, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_105 :
    m8b_16aabab_odBoxOk 3
      ⟨2109, 2141, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_106 :
    m8b_16aabab_odBoxOk 3
      ⟨2141, 2173, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_107 :
    m8b_16aabab_odBoxOk 3
      ⟨2173, 2205, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_108 :
    m8b_16aabab_odBoxOk 3
      ⟨2205, 2237, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_109 :
    m8b_16aabab_odBoxOk 3
      ⟨2237, 2269, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_110 :
    m8b_16aabab_odBoxOk 3
      ⟨2269, 2301, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_111 :
    m8b_16aabab_odBoxOk 3
      ⟨2301, 2333, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_112 :
    m8b_16aabab_odBoxOk 3
      ⟨2333, 2397, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_113 :
    m8b_16aabab_odBoxOk 3
      ⟨2397, 2461, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_114 :
    m8b_16aabab_odBoxOk 3
      ⟨2461, 2525, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_115 :
    m8b_16aabab_odBoxOk 3
      ⟨2525, 2589, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_116 :
    m8b_16aabab_odBoxOk 3
      ⟨2589, 2653, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_117 :
    m8b_16aabab_odBoxOk 3
      ⟨2653, 2717, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_118 :
    m8b_16aabab_odBoxOk 3
      ⟨2717, 2781, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_119 :
    m8b_16aabab_odBoxOk 3
      ⟨2781, 2845, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_120 :
    m8b_16aabab_odBoxOk 3
      ⟨2845, 2909, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_121 :
    m8b_16aabab_odBoxOk 3
      ⟨2909, 2973, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_122 :
    m8b_16aabab_odBoxOk 3
      ⟨2973, 3037, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_123 :
    m8b_16aabab_odBoxOk 3
      ⟨3037, 3101, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_124 :
    m8b_16aabab_odBoxOk 3
      ⟨3101, 3165, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_125 :
    m8b_16aabab_odBoxOk 3
      ⟨3165, 3229, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_126 :
    m8b_16aabab_odBoxOk 3
      ⟨3229, 3293, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_127 :
    m8b_16aabab_odBoxOk 3
      ⟨3293, 3357, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_128 :
    m8b_16aabab_odBoxOk 3
      ⟨3357, 3485, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_129 :
    m8b_16aabab_odBoxOk 3
      ⟨3485, 3613, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_130 :
    m8b_16aabab_odBoxOk 3
      ⟨3613, 3741, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_131 :
    m8b_16aabab_odBoxOk 3
      ⟨3741, 3869, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_132 :
    m8b_16aabab_odBoxOk 3
      ⟨3869, 3997, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_133 :
    m8b_16aabab_odBoxOk 3
      ⟨3997, 4125, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_134 :
    m8b_16aabab_odBoxOk 3
      ⟨4125, 4253, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_135 :
    m8b_16aabab_odBoxOk 3
      ⟨4253, 4381, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_136 :
    m8b_16aabab_odBoxOk 3
      ⟨4381, 4509, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_137 :
    m8b_16aabab_odBoxOk 3
      ⟨4509, 4637, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_138 :
    m8b_16aabab_odBoxOk 3
      ⟨4637, 4765, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_139 :
    m8b_16aabab_odBoxOk 3
      ⟨4765, 5021, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_140 :
    m8b_16aabab_odBoxOk 3
      ⟨5021, 5277, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_141 :
    m8b_16aabab_odBoxOk 3
      ⟨5277, 5533, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_142 :
    m8b_16aabab_odBoxOk 3
      ⟨5533, 5789, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_143 :
    m8b_16aabab_odBoxOk 3
      ⟨5789, 6045, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_144 :
    m8b_16aabab_odBoxOk 3
      ⟨6045, 6301, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_145 :
    m8b_16aabab_odBoxOk 3
      ⟨6301, 6557, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_146 :
    m8b_16aabab_odBoxOk 3
      ⟨6557, 6813, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_147 :
    m8b_16aabab_odBoxOk 3
      ⟨6813, 7069, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_148 :
    m8b_16aabab_odBoxOk 3
      ⟨7069, 7325, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_149 :
    m8b_16aabab_odBoxOk 3
      ⟨7325, 7837, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_150 :
    m8b_16aabab_odBoxOk 3
      ⟨7837, 8349, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_151 :
    m8b_16aabab_odBoxOk 3
      ⟨8349, 8861, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_152 :
    m8b_16aabab_odBoxOk 3
      ⟨8861, 9373, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_153 :
    m8b_16aabab_odBoxOk 3
      ⟨9373, 9885, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_154 :
    m8b_16aabab_odBoxOk 3
      ⟨9885, 10397, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_155 :
    m8b_16aabab_odBoxOk 3
      ⟨10397, 10909, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_156 :
    m8b_16aabab_odBoxOk 3
      ⟨10909, 11421, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_157 :
    m8b_16aabab_odBoxOk 3
      ⟨11421, 12288, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabab_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabab_pPos m8b_16aabab_pNeg m8b_16aabab_pPosCol m8b_16aabab_pNegCol
      4134 4136 10240 10245 8000 3
      48 1
      1253 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabab_pPos m8b_16aabab_pNeg m8b_16aabab_pPosCol m8b_16aabab_pNegCol
      4134 4136 10240 10245 8000 3
      48 1
      4 1 (m8b_16aabab_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_59 <|
  hr
private theorem m8b_16aabab_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabab_pPos m8b_16aabab_pNeg m8b_16aabab_pPosCol m8b_16aabab_pNegCol
      4134 4136 10240 10245 8000 3
      48 1
      2845 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabab_pPos m8b_16aabab_pNeg m8b_16aabab_pPosCol m8b_16aabab_pNegCol
      4134 4136 10240 10245 8000 3
      48 1
      1253 256 (m8b_16aabab_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_119 <|
  hr
private theorem m8b_16aabab_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabab_pPos m8b_16aabab_pNeg m8b_16aabab_pPosCol m8b_16aabab_pNegCol
      4134 4136 10240 10245 8000 3
      48 1
      2845 256 m8b_16aabab_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabab_od3_157 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16aabab_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabab_pPos m8b_16aabab_pNeg m8b_16aabab_pPosCol m8b_16aabab_pNegCol
      4134 4136 10240 10245 8000 3
      48 1
      4 1 m8b_16aabab_od3_boxes = true :=
  m8b_16aabab_od3_ok_s0 <|
  m8b_16aabab_od3_ok_s1 <|
  m8b_16aabab_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
