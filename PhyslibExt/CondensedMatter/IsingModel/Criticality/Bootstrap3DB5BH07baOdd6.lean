/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.390688,1.391094]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5bh_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_07ba_od6_0 :
    b5bh_07ba_odBoxOk 6
      ⟨112, 113, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_1 :
    b5bh_07ba_odBoxOk 6
      ⟨113, 114, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_2 :
    b5bh_07ba_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_3 :
    b5bh_07ba_odBoxOk 6
      ⟨115, 116, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_4 :
    b5bh_07ba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_5 :
    b5bh_07ba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_6 :
    b5bh_07ba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_7 :
    b5bh_07ba_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_8 :
    b5bh_07ba_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_9 :
    b5bh_07ba_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_10 :
    b5bh_07ba_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_11 :
    b5bh_07ba_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_12 :
    b5bh_07ba_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_13 :
    b5bh_07ba_odBoxOk 6
      ⟨245, 246, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_14 :
    b5bh_07ba_odBoxOk 6
      ⟨492, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_15 :
    b5bh_07ba_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_16 :
    b5bh_07ba_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_17 :
    b5bh_07ba_odBoxOk 6
      ⟨495, 496, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_18 :
    b5bh_07ba_odBoxOk 6
      ⟨496, 497, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_19 :
    b5bh_07ba_odBoxOk 6
      ⟨994, 995, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_20 :
    b5bh_07ba_odBoxOk 6
      ⟨995, 996, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_21 :
    b5bh_07ba_odBoxOk 6
      ⟨996, 997, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_22 :
    b5bh_07ba_odBoxOk 6
      ⟨997, 998, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_23 :
    b5bh_07ba_odBoxOk 6
      ⟨998, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_24 :
    b5bh_07ba_odBoxOk 6
      ⟨999, 1001, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_25 :
    b5bh_07ba_odBoxOk 6
      ⟨1001, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_26 :
    b5bh_07ba_odBoxOk 6
      ⟨1003, 1005, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_27 :
    b5bh_07ba_odBoxOk 6
      ⟨1005, 1007, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_28 :
    b5bh_07ba_odBoxOk 6
      ⟨1007, 1009, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_29 :
    b5bh_07ba_odBoxOk 6
      ⟨1009, 1013, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_30 :
    b5bh_07ba_odBoxOk 6
      ⟨1013, 1017, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_31 :
    b5bh_07ba_odBoxOk 6
      ⟨1017, 1021, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_32 :
    b5bh_07ba_odBoxOk 6
      ⟨1021, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_33 :
    b5bh_07ba_odBoxOk 6
      ⟨1025, 1029, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_34 :
    b5bh_07ba_odBoxOk 6
      ⟨1029, 1033, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_35 :
    b5bh_07ba_odBoxOk 6
      ⟨1033, 1041, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_36 :
    b5bh_07ba_odBoxOk 6
      ⟨1041, 1049, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_37 :
    b5bh_07ba_odBoxOk 6
      ⟨1049, 1057, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_38 :
    b5bh_07ba_odBoxOk 6
      ⟨1057, 1065, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_39 :
    b5bh_07ba_odBoxOk 6
      ⟨1065, 1073, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_40 :
    b5bh_07ba_odBoxOk 6
      ⟨1073, 1081, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_41 :
    b5bh_07ba_odBoxOk 6
      ⟨1081, 1089, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_42 :
    b5bh_07ba_odBoxOk 6
      ⟨1089, 1097, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_43 :
    b5bh_07ba_odBoxOk 6
      ⟨1097, 1105, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_44 :
    b5bh_07ba_odBoxOk 6
      ⟨1105, 1113, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_45 :
    b5bh_07ba_odBoxOk 6
      ⟨1113, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_46 :
    b5bh_07ba_odBoxOk 6
      ⟨1121, 1129, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_47 :
    b5bh_07ba_odBoxOk 6
      ⟨1129, 1145, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_48 :
    b5bh_07ba_odBoxOk 6
      ⟨1145, 1161, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_49 :
    b5bh_07ba_odBoxOk 6
      ⟨1161, 1177, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_50 :
    b5bh_07ba_odBoxOk 6
      ⟨1177, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_51 :
    b5bh_07ba_odBoxOk 6
      ⟨1193, 1209, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_52 :
    b5bh_07ba_odBoxOk 6
      ⟨1209, 1225, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_53 :
    b5bh_07ba_odBoxOk 6
      ⟨1225, 1241, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_54 :
    b5bh_07ba_odBoxOk 6
      ⟨1241, 1257, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_55 :
    b5bh_07ba_odBoxOk 6
      ⟨1257, 1273, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_56 :
    b5bh_07ba_odBoxOk 6
      ⟨1273, 1289, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_57 :
    b5bh_07ba_odBoxOk 6
      ⟨1289, 1305, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_58 :
    b5bh_07ba_odBoxOk 6
      ⟨1305, 1321, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_59 :
    b5bh_07ba_odBoxOk 6
      ⟨1321, 1337, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_60 :
    b5bh_07ba_odBoxOk 6
      ⟨1337, 1353, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_61 :
    b5bh_07ba_odBoxOk 6
      ⟨1353, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_62 :
    b5bh_07ba_odBoxOk 6
      ⟨1369, 1385, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_63 :
    b5bh_07ba_odBoxOk 6
      ⟨1385, 1393, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_64 :
    b5bh_07ba_odBoxOk 6
      ⟨1393, 1401, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_65 :
    b5bh_07ba_odBoxOk 6
      ⟨1401, 1409, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_66 :
    b5bh_07ba_odBoxOk 6
      ⟨1409, 1417, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_67 :
    b5bh_07ba_odBoxOk 6
      ⟨1417, 1425, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_68 :
    b5bh_07ba_odBoxOk 6
      ⟨1425, 1433, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_69 :
    b5bh_07ba_odBoxOk 6
      ⟨1433, 1441, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_70 :
    b5bh_07ba_odBoxOk 6
      ⟨1441, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_71 :
    b5bh_07ba_odBoxOk 6
      ⟨1449, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_72 :
    b5bh_07ba_odBoxOk 6
      ⟨1457, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_73 :
    b5bh_07ba_odBoxOk 6
      ⟨1465, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_74 :
    b5bh_07ba_odBoxOk 6
      ⟨1473, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_75 :
    b5bh_07ba_odBoxOk 6
      ⟨1481, 1489, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_76 :
    b5bh_07ba_odBoxOk 6
      ⟨1489, 1497, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_77 :
    b5bh_07ba_odBoxOk 6
      ⟨1497, 1505, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_78 :
    b5bh_07ba_odBoxOk 6
      ⟨1505, 1513, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_79 :
    b5bh_07ba_odBoxOk 6
      ⟨1513, 1521, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_80 :
    b5bh_07ba_odBoxOk 6
      ⟨1521, 1529, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_81 :
    b5bh_07ba_odBoxOk 6
      ⟨1529, 1537, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_82 :
    b5bh_07ba_odBoxOk 6
      ⟨1537, 1545, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_83 :
    b5bh_07ba_odBoxOk 6
      ⟨1545, 1553, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_84 :
    b5bh_07ba_odBoxOk 6
      ⟨1553, 1561, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_85 :
    b5bh_07ba_odBoxOk 6
      ⟨1561, 1569, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_86 :
    b5bh_07ba_odBoxOk 6
      ⟨1569, 1577, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_87 :
    b5bh_07ba_odBoxOk 6
      ⟨1577, 1585, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_88 :
    b5bh_07ba_odBoxOk 6
      ⟨1585, 1593, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_89 :
    b5bh_07ba_odBoxOk 6
      ⟨1593, 1601, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_90 :
    b5bh_07ba_odBoxOk 6
      ⟨1601, 1609, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_91 :
    b5bh_07ba_odBoxOk 6
      ⟨1609, 1617, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_92 :
    b5bh_07ba_odBoxOk 6
      ⟨1617, 1625, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_93 :
    b5bh_07ba_odBoxOk 6
      ⟨1625, 1633, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_94 :
    b5bh_07ba_odBoxOk 6
      ⟨1633, 1641, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_95 :
    b5bh_07ba_odBoxOk 6
      ⟨1641, 1649, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_96 :
    b5bh_07ba_odBoxOk 6
      ⟨1649, 1665, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_97 :
    b5bh_07ba_odBoxOk 6
      ⟨1665, 1681, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_98 :
    b5bh_07ba_odBoxOk 6
      ⟨1681, 1697, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_99 :
    b5bh_07ba_odBoxOk 6
      ⟨1697, 1713, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_100 :
    b5bh_07ba_odBoxOk 6
      ⟨1713, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_101 :
    b5bh_07ba_odBoxOk 6
      ⟨1729, 1745, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_102 :
    b5bh_07ba_odBoxOk 6
      ⟨1745, 1761, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_103 :
    b5bh_07ba_odBoxOk 6
      ⟨1761, 1777, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_104 :
    b5bh_07ba_odBoxOk 6
      ⟨1777, 1793, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_105 :
    b5bh_07ba_odBoxOk 6
      ⟨1793, 1809, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_106 :
    b5bh_07ba_odBoxOk 6
      ⟨1809, 1825, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_107 :
    b5bh_07ba_odBoxOk 6
      ⟨1825, 1841, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_108 :
    b5bh_07ba_odBoxOk 6
      ⟨1841, 1873, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_109 :
    b5bh_07ba_odBoxOk 6
      ⟨1873, 1905, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_110 :
    b5bh_07ba_odBoxOk 6
      ⟨1905, 1937, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_111 :
    b5bh_07ba_odBoxOk 6
      ⟨1937, 1969, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_112 :
    b5bh_07ba_odBoxOk 6
      ⟨1969, 2001, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_113 :
    b5bh_07ba_odBoxOk 6
      ⟨2001, 2033, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_114 :
    b5bh_07ba_odBoxOk 6
      ⟨2033, 2065, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_115 :
    b5bh_07ba_odBoxOk 6
      ⟨2065, 2097, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_116 :
    b5bh_07ba_odBoxOk 6
      ⟨2097, 2129, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_117 :
    b5bh_07ba_odBoxOk 6
      ⟨2129, 2161, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_118 :
    b5bh_07ba_odBoxOk 6
      ⟨2161, 2193, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_119 :
    b5bh_07ba_odBoxOk 6
      ⟨2193, 2225, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_120 :
    b5bh_07ba_odBoxOk 6
      ⟨2225, 2257, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_121 :
    b5bh_07ba_odBoxOk 6
      ⟨2257, 2321, 128, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_122 :
    b5bh_07ba_odBoxOk 6
      ⟨2321, 2385, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_123 :
    b5bh_07ba_odBoxOk 6
      ⟨2385, 2449, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_124 :
    b5bh_07ba_odBoxOk 6
      ⟨2449, 2513, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_125 :
    b5bh_07ba_odBoxOk 6
      ⟨2513, 2577, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_126 :
    b5bh_07ba_odBoxOk 6
      ⟨2577, 2641, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_127 :
    b5bh_07ba_odBoxOk 6
      ⟨2641, 2705, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_128 :
    b5bh_07ba_odBoxOk 6
      ⟨2705, 2769, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_129 :
    b5bh_07ba_odBoxOk 6
      ⟨2769, 2833, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_130 :
    b5bh_07ba_odBoxOk 6
      ⟨2833, 2897, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_131 :
    b5bh_07ba_odBoxOk 6
      ⟨2897, 2961, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_132 :
    b5bh_07ba_odBoxOk 6
      ⟨2961, 3025, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_133 :
    b5bh_07ba_odBoxOk 6
      ⟨3025, 3089, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_134 :
    b5bh_07ba_odBoxOk 6
      ⟨3089, 3153, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_135 :
    b5bh_07ba_odBoxOk 6
      ⟨3153, 3217, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_136 :
    b5bh_07ba_odBoxOk 6
      ⟨3217, 3345, 128, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_137 :
    b5bh_07ba_odBoxOk 6
      ⟨3345, 3473, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_138 :
    b5bh_07ba_odBoxOk 6
      ⟨3473, 3601, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_139 :
    b5bh_07ba_odBoxOk 6
      ⟨3601, 3729, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_140 :
    b5bh_07ba_odBoxOk 6
      ⟨3729, 3857, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_141 :
    b5bh_07ba_odBoxOk 6
      ⟨3857, 3985, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_142 :
    b5bh_07ba_odBoxOk 6
      ⟨3985, 4113, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_143 :
    b5bh_07ba_odBoxOk 6
      ⟨4113, 4241, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_144 :
    b5bh_07ba_odBoxOk 6
      ⟨4241, 4369, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_145 :
    b5bh_07ba_odBoxOk 6
      ⟨4369, 4497, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_146 :
    b5bh_07ba_odBoxOk 6
      ⟨4497, 4625, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_147 :
    b5bh_07ba_odBoxOk 6
      ⟨4625, 4753, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_148 :
    b5bh_07ba_odBoxOk 6
      ⟨4753, 4881, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_149 :
    b5bh_07ba_odBoxOk 6
      ⟨4881, 5009, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_150 :
    b5bh_07ba_odBoxOk 6
      ⟨5009, 5137, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_151 :
    b5bh_07ba_odBoxOk 6
      ⟨5137, 5265, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_152 :
    b5bh_07ba_odBoxOk 6
      ⟨5265, 5521, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_153 :
    b5bh_07ba_odBoxOk 6
      ⟨5521, 5777, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_154 :
    b5bh_07ba_odBoxOk 6
      ⟨11554, 11921, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_155 :
    b5bh_07ba_odBoxOk 6
      ⟨11921, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 6
      48 1
      1337 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 6
      48 1
      7 1 (b5bh_07ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_59 <|
  hr
private theorem b5bh_07ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 6
      48 1
      2225 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 6
      48 1
      1337 128 (b5bh_07ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_119 <|
  hr
private theorem b5bh_07ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 6
      48 1
      2225 128 b5bh_07ba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_od6_155 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_07ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_pPos b5bh_07ba_pNeg b5bh_07ba_pPosCol b5bh_07ba_pNegCol
      82888 82944 222510 222575 160000 6
      48 1
      7 1 b5bh_07ba_od6_boxes = true :=
  b5bh_07ba_od6_ok_s0 <|
  b5bh_07ba_od6_ok_s1 <|
  b5bh_07ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
