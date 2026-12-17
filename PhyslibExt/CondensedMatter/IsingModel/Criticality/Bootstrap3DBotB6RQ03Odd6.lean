/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ03Core

/-!
# Mixed Odd Chunk 6 for `[0.517,0.51735]x[1.3964,1.3966]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6rq_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_03_od6_0 :
    b6rq_03_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_1 :
    b6rq_03_odBoxOk 6
      ⟨113, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_2 :
    b6rq_03_odBoxOk 6
      ⟨115, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_3 :
    b6rq_03_odBoxOk 6
      ⟨117, 118, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_4 :
    b6rq_03_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_5 :
    b6rq_03_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_6 :
    b6rq_03_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_7 :
    b6rq_03_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_8 :
    b6rq_03_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_9 :
    b6rq_03_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_10 :
    b6rq_03_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_11 :
    b6rq_03_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_12 :
    b6rq_03_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_13 :
    b6rq_03_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_14 :
    b6rq_03_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_15 :
    b6rq_03_odBoxOk 6
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_16 :
    b6rq_03_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_17 :
    b6rq_03_odBoxOk 6
      ⟨503, 504, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_18 :
    b6rq_03_odBoxOk 6
      ⟨504, 505, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_19 :
    b6rq_03_odBoxOk 6
      ⟨1010, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_20 :
    b6rq_03_odBoxOk 6
      ⟨1011, 1013, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_21 :
    b6rq_03_odBoxOk 6
      ⟨1013, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_22 :
    b6rq_03_odBoxOk 6
      ⟨1015, 1017, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_23 :
    b6rq_03_odBoxOk 6
      ⟨1017, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_24 :
    b6rq_03_odBoxOk 6
      ⟨1019, 1021, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_25 :
    b6rq_03_odBoxOk 6
      ⟨1021, 1025, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_26 :
    b6rq_03_odBoxOk 6
      ⟨1025, 1029, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_27 :
    b6rq_03_odBoxOk 6
      ⟨1029, 1033, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_28 :
    b6rq_03_odBoxOk 6
      ⟨1033, 1037, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_29 :
    b6rq_03_odBoxOk 6
      ⟨1037, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_30 :
    b6rq_03_odBoxOk 6
      ⟨1041, 1049, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_31 :
    b6rq_03_odBoxOk 6
      ⟨1049, 1057, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_32 :
    b6rq_03_odBoxOk 6
      ⟨1057, 1065, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_33 :
    b6rq_03_odBoxOk 6
      ⟨1065, 1073, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_34 :
    b6rq_03_odBoxOk 6
      ⟨1073, 1081, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_35 :
    b6rq_03_odBoxOk 6
      ⟨1081, 1089, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_36 :
    b6rq_03_odBoxOk 6
      ⟨1089, 1097, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_37 :
    b6rq_03_odBoxOk 6
      ⟨1097, 1105, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_38 :
    b6rq_03_odBoxOk 6
      ⟨1105, 1121, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_39 :
    b6rq_03_odBoxOk 6
      ⟨1121, 1137, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_40 :
    b6rq_03_odBoxOk 6
      ⟨1137, 1153, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_41 :
    b6rq_03_odBoxOk 6
      ⟨1153, 1169, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_42 :
    b6rq_03_odBoxOk 6
      ⟨1169, 1185, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_43 :
    b6rq_03_odBoxOk 6
      ⟨1185, 1201, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_44 :
    b6rq_03_odBoxOk 6
      ⟨1201, 1217, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_45 :
    b6rq_03_odBoxOk 6
      ⟨1217, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_46 :
    b6rq_03_odBoxOk 6
      ⟨1233, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_47 :
    b6rq_03_odBoxOk 6
      ⟨1249, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_48 :
    b6rq_03_odBoxOk 6
      ⟨1265, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_49 :
    b6rq_03_odBoxOk 6
      ⟨1281, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_50 :
    b6rq_03_odBoxOk 6
      ⟨1297, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_51 :
    b6rq_03_odBoxOk 6
      ⟨1313, 1329, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_52 :
    b6rq_03_odBoxOk 6
      ⟨1329, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_53 :
    b6rq_03_odBoxOk 6
      ⟨1345, 1361, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_54 :
    b6rq_03_odBoxOk 6
      ⟨1361, 1377, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_55 :
    b6rq_03_odBoxOk 6
      ⟨1377, 1393, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_56 :
    b6rq_03_odBoxOk 6
      ⟨1393, 1409, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_57 :
    b6rq_03_odBoxOk 6
      ⟨1409, 1425, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_58 :
    b6rq_03_odBoxOk 6
      ⟨1425, 1441, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_59 :
    b6rq_03_odBoxOk 6
      ⟨1441, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_60 :
    b6rq_03_odBoxOk 6
      ⟨1449, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_61 :
    b6rq_03_odBoxOk 6
      ⟨1457, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_62 :
    b6rq_03_odBoxOk 6
      ⟨1465, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_63 :
    b6rq_03_odBoxOk 6
      ⟨1473, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_64 :
    b6rq_03_odBoxOk 6
      ⟨1481, 1489, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_65 :
    b6rq_03_odBoxOk 6
      ⟨1489, 1497, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_66 :
    b6rq_03_odBoxOk 6
      ⟨1497, 1505, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_67 :
    b6rq_03_odBoxOk 6
      ⟨1505, 1513, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_68 :
    b6rq_03_odBoxOk 6
      ⟨1513, 1521, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_69 :
    b6rq_03_odBoxOk 6
      ⟨1521, 1529, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_70 :
    b6rq_03_odBoxOk 6
      ⟨1529, 1533, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_71 :
    b6rq_03_odBoxOk 6
      ⟨1533, 1537, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_72 :
    b6rq_03_odBoxOk 6
      ⟨1537, 1541, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_73 :
    b6rq_03_odBoxOk 6
      ⟨1541, 1545, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_74 :
    b6rq_03_odBoxOk 6
      ⟨1545, 1549, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_75 :
    b6rq_03_odBoxOk 6
      ⟨1549, 1553, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_76 :
    b6rq_03_odBoxOk 6
      ⟨1553, 1557, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_77 :
    b6rq_03_odBoxOk 6
      ⟨1557, 1561, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_78 :
    b6rq_03_odBoxOk 6
      ⟨1561, 1565, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_79 :
    b6rq_03_odBoxOk 6
      ⟨1565, 1569, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_80 :
    b6rq_03_odBoxOk 6
      ⟨1569, 1573, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_81 :
    b6rq_03_odBoxOk 6
      ⟨1573, 1577, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_82 :
    b6rq_03_odBoxOk 6
      ⟨1577, 1585, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_83 :
    b6rq_03_odBoxOk 6
      ⟨1585, 1593, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_84 :
    b6rq_03_odBoxOk 6
      ⟨1593, 1601, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_85 :
    b6rq_03_odBoxOk 6
      ⟨1601, 1609, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_86 :
    b6rq_03_odBoxOk 6
      ⟨1609, 1617, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_87 :
    b6rq_03_odBoxOk 6
      ⟨1617, 1625, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_88 :
    b6rq_03_odBoxOk 6
      ⟨1625, 1633, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_89 :
    b6rq_03_odBoxOk 6
      ⟨1633, 1641, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_90 :
    b6rq_03_odBoxOk 6
      ⟨1641, 1649, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_91 :
    b6rq_03_odBoxOk 6
      ⟨1649, 1665, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_92 :
    b6rq_03_odBoxOk 6
      ⟨1665, 1681, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_93 :
    b6rq_03_odBoxOk 6
      ⟨1681, 1697, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_94 :
    b6rq_03_odBoxOk 6
      ⟨1697, 1713, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_95 :
    b6rq_03_odBoxOk 6
      ⟨1713, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_96 :
    b6rq_03_odBoxOk 6
      ⟨1729, 1745, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_97 :
    b6rq_03_odBoxOk 6
      ⟨1745, 1761, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_98 :
    b6rq_03_odBoxOk 6
      ⟨1761, 1777, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_99 :
    b6rq_03_odBoxOk 6
      ⟨1777, 1793, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_100 :
    b6rq_03_odBoxOk 6
      ⟨1793, 1809, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_101 :
    b6rq_03_odBoxOk 6
      ⟨1809, 1841, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_102 :
    b6rq_03_odBoxOk 6
      ⟨1841, 1873, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_103 :
    b6rq_03_odBoxOk 6
      ⟨1873, 1905, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_104 :
    b6rq_03_odBoxOk 6
      ⟨1905, 1937, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_105 :
    b6rq_03_odBoxOk 6
      ⟨1937, 1969, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_106 :
    b6rq_03_odBoxOk 6
      ⟨1969, 2001, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_107 :
    b6rq_03_odBoxOk 6
      ⟨2001, 2033, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_108 :
    b6rq_03_odBoxOk 6
      ⟨2033, 2065, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_109 :
    b6rq_03_odBoxOk 6
      ⟨2065, 2097, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_110 :
    b6rq_03_odBoxOk 6
      ⟨2097, 2129, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_111 :
    b6rq_03_odBoxOk 6
      ⟨2129, 2161, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_112 :
    b6rq_03_odBoxOk 6
      ⟨2161, 2225, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_113 :
    b6rq_03_odBoxOk 6
      ⟨2225, 2289, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_114 :
    b6rq_03_odBoxOk 6
      ⟨2289, 2353, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_115 :
    b6rq_03_odBoxOk 6
      ⟨2353, 2417, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_116 :
    b6rq_03_odBoxOk 6
      ⟨2417, 2481, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_117 :
    b6rq_03_odBoxOk 6
      ⟨2481, 2545, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_118 :
    b6rq_03_odBoxOk 6
      ⟨2545, 2609, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_119 :
    b6rq_03_odBoxOk 6
      ⟨2609, 2673, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_120 :
    b6rq_03_odBoxOk 6
      ⟨2673, 2737, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_121 :
    b6rq_03_odBoxOk 6
      ⟨2737, 2801, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_122 :
    b6rq_03_odBoxOk 6
      ⟨2801, 2865, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_123 :
    b6rq_03_odBoxOk 6
      ⟨2865, 2929, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_124 :
    b6rq_03_odBoxOk 6
      ⟨2929, 2993, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_125 :
    b6rq_03_odBoxOk 6
      ⟨2993, 3121, 128, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_126 :
    b6rq_03_odBoxOk 6
      ⟨3121, 3249, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_127 :
    b6rq_03_odBoxOk 6
      ⟨3249, 3377, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_128 :
    b6rq_03_odBoxOk 6
      ⟨3377, 3505, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_129 :
    b6rq_03_odBoxOk 6
      ⟨3505, 3633, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_130 :
    b6rq_03_odBoxOk 6
      ⟨3633, 3761, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_131 :
    b6rq_03_odBoxOk 6
      ⟨3761, 3889, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_132 :
    b6rq_03_odBoxOk 6
      ⟨3889, 4017, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_133 :
    b6rq_03_odBoxOk 6
      ⟨4017, 4145, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_134 :
    b6rq_03_odBoxOk 6
      ⟨4145, 4273, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_135 :
    b6rq_03_odBoxOk 6
      ⟨4273, 4401, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_136 :
    b6rq_03_odBoxOk 6
      ⟨4401, 4529, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_137 :
    b6rq_03_odBoxOk 6
      ⟨4529, 4657, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_138 :
    b6rq_03_odBoxOk 6
      ⟨4657, 4785, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_139 :
    b6rq_03_odBoxOk 6
      ⟨4785, 4913, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_140 :
    b6rq_03_odBoxOk 6
      ⟨4913, 5169, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_141 :
    b6rq_03_odBoxOk 6
      ⟨5169, 5425, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_142 :
    b6rq_03_odBoxOk 6
      ⟨5425, 5681, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_143 :
    b6rq_03_odBoxOk 6
      ⟨11362, 11825, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_144 :
    b6rq_03_odBoxOk 6
      ⟨11825, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 6
      48 1
      1449 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 6
      48 1
      7 1 (b6rq_03_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_59 <|
  hr
private theorem b6rq_03_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 6
      48 1
      2673 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 6
      48 1
      1449 128 (b6rq_03_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_119 <|
  hr
private theorem b6rq_03_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 6
      48 1
      2673 128 b6rq_03_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od6_144 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_03_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 6
      48 1
      7 1 b6rq_03_od6_boxes = true :=
  b6rq_03_od6_ok_s0 <|
  b6rq_03_od6_ok_s1 <|
  b6rq_03_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
