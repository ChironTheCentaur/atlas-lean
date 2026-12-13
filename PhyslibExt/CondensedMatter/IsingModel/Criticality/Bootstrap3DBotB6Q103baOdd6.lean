/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.518225]x[1.396,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6q1_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03ba_od6_0 :
    b6q1_03ba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_1 :
    b6q1_03ba_odBoxOk 6
      ⟨113, 115, 16, 41, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_2 :
    b6q1_03ba_odBoxOk 6
      ⟨115, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_3 :
    b6q1_03ba_odBoxOk 6
      ⟨117, 118, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_4 :
    b6q1_03ba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_5 :
    b6q1_03ba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_6 :
    b6q1_03ba_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_7 :
    b6q1_03ba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_8 :
    b6q1_03ba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_9 :
    b6q1_03ba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_10 :
    b6q1_03ba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_11 :
    b6q1_03ba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_12 :
    b6q1_03ba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_13 :
    b6q1_03ba_odBoxOk 6
      ⟨249, 250, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_14 :
    b6q1_03ba_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_15 :
    b6q1_03ba_odBoxOk 6
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_16 :
    b6q1_03ba_odBoxOk 6
      ⟨502, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_17 :
    b6q1_03ba_odBoxOk 6
      ⟨503, 504, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_18 :
    b6q1_03ba_odBoxOk 6
      ⟨1008, 1009, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_19 :
    b6q1_03ba_odBoxOk 6
      ⟨1009, 1010, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_20 :
    b6q1_03ba_odBoxOk 6
      ⟨1010, 1011, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_21 :
    b6q1_03ba_odBoxOk 6
      ⟨1011, 1012, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_22 :
    b6q1_03ba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_23 :
    b6q1_03ba_odBoxOk 6
      ⟨1013, 1015, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_24 :
    b6q1_03ba_odBoxOk 6
      ⟨1015, 1017, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_25 :
    b6q1_03ba_odBoxOk 6
      ⟨1017, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_26 :
    b6q1_03ba_odBoxOk 6
      ⟨1019, 1021, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_27 :
    b6q1_03ba_odBoxOk 6
      ⟨1021, 1025, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_28 :
    b6q1_03ba_odBoxOk 6
      ⟨1025, 1029, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_29 :
    b6q1_03ba_odBoxOk 6
      ⟨1029, 1033, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_30 :
    b6q1_03ba_odBoxOk 6
      ⟨1033, 1037, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_31 :
    b6q1_03ba_odBoxOk 6
      ⟨1037, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_32 :
    b6q1_03ba_odBoxOk 6
      ⟨1041, 1049, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_33 :
    b6q1_03ba_odBoxOk 6
      ⟨1049, 1057, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_34 :
    b6q1_03ba_odBoxOk 6
      ⟨1057, 1065, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_35 :
    b6q1_03ba_odBoxOk 6
      ⟨1065, 1073, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_36 :
    b6q1_03ba_odBoxOk 6
      ⟨1073, 1081, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_37 :
    b6q1_03ba_odBoxOk 6
      ⟨1081, 1089, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_38 :
    b6q1_03ba_odBoxOk 6
      ⟨1089, 1097, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_39 :
    b6q1_03ba_odBoxOk 6
      ⟨1097, 1113, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_40 :
    b6q1_03ba_odBoxOk 6
      ⟨1113, 1129, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_41 :
    b6q1_03ba_odBoxOk 6
      ⟨1129, 1145, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_42 :
    b6q1_03ba_odBoxOk 6
      ⟨1145, 1161, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_43 :
    b6q1_03ba_odBoxOk 6
      ⟨1161, 1177, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_44 :
    b6q1_03ba_odBoxOk 6
      ⟨1177, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_45 :
    b6q1_03ba_odBoxOk 6
      ⟨1193, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_46 :
    b6q1_03ba_odBoxOk 6
      ⟨1209, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_47 :
    b6q1_03ba_odBoxOk 6
      ⟨1225, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_48 :
    b6q1_03ba_odBoxOk 6
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_49 :
    b6q1_03ba_odBoxOk 6
      ⟨1257, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_50 :
    b6q1_03ba_odBoxOk 6
      ⟨1273, 1289, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_51 :
    b6q1_03ba_odBoxOk 6
      ⟨1289, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_52 :
    b6q1_03ba_odBoxOk 6
      ⟨1305, 1321, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_53 :
    b6q1_03ba_odBoxOk 6
      ⟨1321, 1337, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_54 :
    b6q1_03ba_odBoxOk 6
      ⟨1337, 1353, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_55 :
    b6q1_03ba_odBoxOk 6
      ⟨1353, 1369, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_56 :
    b6q1_03ba_odBoxOk 6
      ⟨1369, 1385, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_57 :
    b6q1_03ba_odBoxOk 6
      ⟨1385, 1401, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_58 :
    b6q1_03ba_odBoxOk 6
      ⟨1401, 1417, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_59 :
    b6q1_03ba_odBoxOk 6
      ⟨1417, 1433, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_60 :
    b6q1_03ba_odBoxOk 6
      ⟨1433, 1449, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_61 :
    b6q1_03ba_odBoxOk 6
      ⟨1449, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_62 :
    b6q1_03ba_odBoxOk 6
      ⟨1457, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_63 :
    b6q1_03ba_odBoxOk 6
      ⟨1465, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_64 :
    b6q1_03ba_odBoxOk 6
      ⟨1473, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_65 :
    b6q1_03ba_odBoxOk 6
      ⟨1481, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_66 :
    b6q1_03ba_odBoxOk 6
      ⟨1489, 1497, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_67 :
    b6q1_03ba_odBoxOk 6
      ⟨1497, 1505, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_68 :
    b6q1_03ba_odBoxOk 6
      ⟨1505, 1513, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_69 :
    b6q1_03ba_odBoxOk 6
      ⟨1513, 1521, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_70 :
    b6q1_03ba_odBoxOk 6
      ⟨1521, 1529, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_71 :
    b6q1_03ba_odBoxOk 6
      ⟨1529, 1537, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_72 :
    b6q1_03ba_odBoxOk 6
      ⟨1537, 1541, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_73 :
    b6q1_03ba_odBoxOk 6
      ⟨1541, 1545, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_74 :
    b6q1_03ba_odBoxOk 6
      ⟨1545, 1549, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_75 :
    b6q1_03ba_odBoxOk 6
      ⟨1549, 1553, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_76 :
    b6q1_03ba_odBoxOk 6
      ⟨1553, 1557, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_77 :
    b6q1_03ba_odBoxOk 6
      ⟨1557, 1561, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_78 :
    b6q1_03ba_odBoxOk 6
      ⟨1561, 1565, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_79 :
    b6q1_03ba_odBoxOk 6
      ⟨1565, 1569, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_80 :
    b6q1_03ba_odBoxOk 6
      ⟨1569, 1573, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_81 :
    b6q1_03ba_odBoxOk 6
      ⟨1573, 1577, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_82 :
    b6q1_03ba_odBoxOk 6
      ⟨1577, 1581, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_83 :
    b6q1_03ba_odBoxOk 6
      ⟨1581, 1585, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_84 :
    b6q1_03ba_odBoxOk 6
      ⟨1585, 1589, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_85 :
    b6q1_03ba_odBoxOk 6
      ⟨1589, 1593, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_86 :
    b6q1_03ba_odBoxOk 6
      ⟨1593, 1601, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_87 :
    b6q1_03ba_odBoxOk 6
      ⟨1601, 1609, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_88 :
    b6q1_03ba_odBoxOk 6
      ⟨1609, 1617, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_89 :
    b6q1_03ba_odBoxOk 6
      ⟨1617, 1625, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_90 :
    b6q1_03ba_odBoxOk 6
      ⟨1625, 1633, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_91 :
    b6q1_03ba_odBoxOk 6
      ⟨1633, 1641, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_92 :
    b6q1_03ba_odBoxOk 6
      ⟨1641, 1649, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_93 :
    b6q1_03ba_odBoxOk 6
      ⟨1649, 1657, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_94 :
    b6q1_03ba_odBoxOk 6
      ⟨1657, 1673, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_95 :
    b6q1_03ba_odBoxOk 6
      ⟨1673, 1689, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_96 :
    b6q1_03ba_odBoxOk 6
      ⟨1689, 1705, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_97 :
    b6q1_03ba_odBoxOk 6
      ⟨1705, 1721, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_98 :
    b6q1_03ba_odBoxOk 6
      ⟨1721, 1737, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_99 :
    b6q1_03ba_odBoxOk 6
      ⟨1737, 1753, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_100 :
    b6q1_03ba_odBoxOk 6
      ⟨1753, 1769, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_101 :
    b6q1_03ba_odBoxOk 6
      ⟨1769, 1785, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_102 :
    b6q1_03ba_odBoxOk 6
      ⟨1785, 1801, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_103 :
    b6q1_03ba_odBoxOk 6
      ⟨1801, 1817, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_104 :
    b6q1_03ba_odBoxOk 6
      ⟨1817, 1849, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_105 :
    b6q1_03ba_odBoxOk 6
      ⟨1849, 1881, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_106 :
    b6q1_03ba_odBoxOk 6
      ⟨1881, 1913, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_107 :
    b6q1_03ba_odBoxOk 6
      ⟨1913, 1945, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_108 :
    b6q1_03ba_odBoxOk 6
      ⟨1945, 1977, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_109 :
    b6q1_03ba_odBoxOk 6
      ⟨1977, 2009, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_110 :
    b6q1_03ba_odBoxOk 6
      ⟨2009, 2041, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_111 :
    b6q1_03ba_odBoxOk 6
      ⟨2041, 2073, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_112 :
    b6q1_03ba_odBoxOk 6
      ⟨2073, 2105, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_113 :
    b6q1_03ba_odBoxOk 6
      ⟨2105, 2137, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_114 :
    b6q1_03ba_odBoxOk 6
      ⟨2137, 2169, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_115 :
    b6q1_03ba_odBoxOk 6
      ⟨2169, 2233, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_116 :
    b6q1_03ba_odBoxOk 6
      ⟨2233, 2297, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_117 :
    b6q1_03ba_odBoxOk 6
      ⟨2297, 2361, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_118 :
    b6q1_03ba_odBoxOk 6
      ⟨2361, 2425, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_119 :
    b6q1_03ba_odBoxOk 6
      ⟨2425, 2489, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_120 :
    b6q1_03ba_odBoxOk 6
      ⟨2489, 2553, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_121 :
    b6q1_03ba_odBoxOk 6
      ⟨2553, 2617, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_122 :
    b6q1_03ba_odBoxOk 6
      ⟨2617, 2681, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_123 :
    b6q1_03ba_odBoxOk 6
      ⟨2681, 2745, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_124 :
    b6q1_03ba_odBoxOk 6
      ⟨2745, 2809, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_125 :
    b6q1_03ba_odBoxOk 6
      ⟨2809, 2873, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_126 :
    b6q1_03ba_odBoxOk 6
      ⟨2873, 2937, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_127 :
    b6q1_03ba_odBoxOk 6
      ⟨2937, 3001, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_128 :
    b6q1_03ba_odBoxOk 6
      ⟨3001, 3129, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_129 :
    b6q1_03ba_odBoxOk 6
      ⟨3129, 3257, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_130 :
    b6q1_03ba_odBoxOk 6
      ⟨3257, 3385, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_131 :
    b6q1_03ba_odBoxOk 6
      ⟨3385, 3513, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_132 :
    b6q1_03ba_odBoxOk 6
      ⟨3513, 3641, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_133 :
    b6q1_03ba_odBoxOk 6
      ⟨3641, 3769, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_134 :
    b6q1_03ba_odBoxOk 6
      ⟨3769, 3897, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_135 :
    b6q1_03ba_odBoxOk 6
      ⟨3897, 4025, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_136 :
    b6q1_03ba_odBoxOk 6
      ⟨4025, 4153, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_137 :
    b6q1_03ba_odBoxOk 6
      ⟨4153, 4281, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_138 :
    b6q1_03ba_odBoxOk 6
      ⟨4281, 4409, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_139 :
    b6q1_03ba_odBoxOk 6
      ⟨4409, 4537, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_140 :
    b6q1_03ba_odBoxOk 6
      ⟨4537, 4665, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_141 :
    b6q1_03ba_odBoxOk 6
      ⟨4665, 4793, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_142 :
    b6q1_03ba_odBoxOk 6
      ⟨4793, 5049, 128, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_143 :
    b6q1_03ba_odBoxOk 6
      ⟨5049, 5305, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_144 :
    b6q1_03ba_odBoxOk 6
      ⟨5305, 5561, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_145 :
    b6q1_03ba_odBoxOk 6
      ⟨5561, 5817, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_146 :
    b6q1_03ba_odBoxOk 6
      ⟨5817, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 6
      48 1
      1433 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 6
      48 1
      7 1 (b6q1_03ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_59 <|
  hr
private theorem b6q1_03ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 6
      48 1
      2489 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 6
      48 1
      1433 128 (b6q1_03ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_119 <|
  hr
private theorem b6q1_03ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 6
      48 1
      2489 128 b6q1_03ba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od6_146 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 6
      48 1
      7 1 b6q1_03ba_od6_boxes = true :=
  b6q1_03ba_od6_ok_s0 <|
  b6q1_03ba_od6_ok_s1 <|
  b6q1_03ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
