/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00baCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.518225]x[1.392,1.3925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6as_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00ba_od6_0 :
    b6as_00ba_odBoxOk 6
      ⟨56, 57, 8, 41, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_1 :
    b6as_00ba_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_2 :
    b6as_00ba_odBoxOk 6
      ⟨58, 59, 8, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_3 :
    b6as_00ba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_4 :
    b6as_00ba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_5 :
    b6as_00ba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_6 :
    b6as_00ba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_7 :
    b6as_00ba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_8 :
    b6as_00ba_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_9 :
    b6as_00ba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_10 :
    b6as_00ba_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_11 :
    b6as_00ba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_12 :
    b6as_00ba_odBoxOk 6
      ⟨249, 250, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_13 :
    b6as_00ba_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_14 :
    b6as_00ba_odBoxOk 6
      ⟨501, 502, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_15 :
    b6as_00ba_odBoxOk 6
      ⟨502, 503, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_16 :
    b6as_00ba_odBoxOk 6
      ⟨1006, 1007, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_17 :
    b6as_00ba_odBoxOk 6
      ⟨1007, 1008, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_18 :
    b6as_00ba_odBoxOk 6
      ⟨1008, 1009, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_19 :
    b6as_00ba_odBoxOk 6
      ⟨1009, 1010, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_20 :
    b6as_00ba_odBoxOk 6
      ⟨1010, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_21 :
    b6as_00ba_odBoxOk 6
      ⟨1011, 1013, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_22 :
    b6as_00ba_odBoxOk 6
      ⟨1013, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_23 :
    b6as_00ba_odBoxOk 6
      ⟨1015, 1017, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_24 :
    b6as_00ba_odBoxOk 6
      ⟨1017, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_25 :
    b6as_00ba_odBoxOk 6
      ⟨1019, 1023, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_26 :
    b6as_00ba_odBoxOk 6
      ⟨1023, 1027, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_27 :
    b6as_00ba_odBoxOk 6
      ⟨1027, 1031, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_28 :
    b6as_00ba_odBoxOk 6
      ⟨1031, 1035, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_29 :
    b6as_00ba_odBoxOk 6
      ⟨1035, 1043, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_30 :
    b6as_00ba_odBoxOk 6
      ⟨1043, 1051, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_31 :
    b6as_00ba_odBoxOk 6
      ⟨1051, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_32 :
    b6as_00ba_odBoxOk 6
      ⟨1059, 1067, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_33 :
    b6as_00ba_odBoxOk 6
      ⟨1067, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_34 :
    b6as_00ba_odBoxOk 6
      ⟨1075, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_35 :
    b6as_00ba_odBoxOk 6
      ⟨1083, 1091, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_36 :
    b6as_00ba_odBoxOk 6
      ⟨1091, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_37 :
    b6as_00ba_odBoxOk 6
      ⟨1099, 1115, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_38 :
    b6as_00ba_odBoxOk 6
      ⟨1115, 1131, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_39 :
    b6as_00ba_odBoxOk 6
      ⟨1131, 1147, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_40 :
    b6as_00ba_odBoxOk 6
      ⟨1147, 1163, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_41 :
    b6as_00ba_odBoxOk 6
      ⟨1163, 1179, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_42 :
    b6as_00ba_odBoxOk 6
      ⟨1179, 1195, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_43 :
    b6as_00ba_odBoxOk 6
      ⟨1195, 1211, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_44 :
    b6as_00ba_odBoxOk 6
      ⟨1211, 1227, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_45 :
    b6as_00ba_odBoxOk 6
      ⟨1227, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_46 :
    b6as_00ba_odBoxOk 6
      ⟨1243, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_47 :
    b6as_00ba_odBoxOk 6
      ⟨1259, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_48 :
    b6as_00ba_odBoxOk 6
      ⟨1275, 1291, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_49 :
    b6as_00ba_odBoxOk 6
      ⟨1291, 1307, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_50 :
    b6as_00ba_odBoxOk 6
      ⟨1307, 1323, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_51 :
    b6as_00ba_odBoxOk 6
      ⟨1323, 1339, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_52 :
    b6as_00ba_odBoxOk 6
      ⟨1339, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_53 :
    b6as_00ba_odBoxOk 6
      ⟨1355, 1371, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_54 :
    b6as_00ba_odBoxOk 6
      ⟨1371, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_55 :
    b6as_00ba_odBoxOk 6
      ⟨1387, 1403, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_56 :
    b6as_00ba_odBoxOk 6
      ⟨1403, 1419, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_57 :
    b6as_00ba_odBoxOk 6
      ⟨1419, 1435, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_58 :
    b6as_00ba_odBoxOk 6
      ⟨1435, 1451, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_59 :
    b6as_00ba_odBoxOk 6
      ⟨1451, 1459, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_60 :
    b6as_00ba_odBoxOk 6
      ⟨1459, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_61 :
    b6as_00ba_odBoxOk 6
      ⟨1467, 1475, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_62 :
    b6as_00ba_odBoxOk 6
      ⟨1475, 1483, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_63 :
    b6as_00ba_odBoxOk 6
      ⟨1483, 1491, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_64 :
    b6as_00ba_odBoxOk 6
      ⟨1491, 1499, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_65 :
    b6as_00ba_odBoxOk 6
      ⟨1499, 1507, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_66 :
    b6as_00ba_odBoxOk 6
      ⟨1507, 1515, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_67 :
    b6as_00ba_odBoxOk 6
      ⟨1515, 1523, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_68 :
    b6as_00ba_odBoxOk 6
      ⟨1523, 1531, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_69 :
    b6as_00ba_odBoxOk 6
      ⟨1531, 1535, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_70 :
    b6as_00ba_odBoxOk 6
      ⟨1535, 1539, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_71 :
    b6as_00ba_odBoxOk 6
      ⟨1539, 1543, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_72 :
    b6as_00ba_odBoxOk 6
      ⟨1543, 1547, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_73 :
    b6as_00ba_odBoxOk 6
      ⟨1547, 1551, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_74 :
    b6as_00ba_odBoxOk 6
      ⟨1551, 1555, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_75 :
    b6as_00ba_odBoxOk 6
      ⟨1555, 1559, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_76 :
    b6as_00ba_odBoxOk 6
      ⟨1559, 1563, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_77 :
    b6as_00ba_odBoxOk 6
      ⟨1563, 1567, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_78 :
    b6as_00ba_odBoxOk 6
      ⟨1567, 1571, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_79 :
    b6as_00ba_odBoxOk 6
      ⟨1571, 1575, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_80 :
    b6as_00ba_odBoxOk 6
      ⟨1575, 1579, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_81 :
    b6as_00ba_odBoxOk 6
      ⟨1579, 1583, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_82 :
    b6as_00ba_odBoxOk 6
      ⟨1583, 1587, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_83 :
    b6as_00ba_odBoxOk 6
      ⟨1587, 1595, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_84 :
    b6as_00ba_odBoxOk 6
      ⟨1595, 1603, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_85 :
    b6as_00ba_odBoxOk 6
      ⟨1603, 1611, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_86 :
    b6as_00ba_odBoxOk 6
      ⟨1611, 1619, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_87 :
    b6as_00ba_odBoxOk 6
      ⟨1619, 1627, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_88 :
    b6as_00ba_odBoxOk 6
      ⟨1627, 1635, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_89 :
    b6as_00ba_odBoxOk 6
      ⟨1635, 1643, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_90 :
    b6as_00ba_odBoxOk 6
      ⟨1643, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_91 :
    b6as_00ba_odBoxOk 6
      ⟨1651, 1667, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_92 :
    b6as_00ba_odBoxOk 6
      ⟨1667, 1683, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_93 :
    b6as_00ba_odBoxOk 6
      ⟨1683, 1699, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_94 :
    b6as_00ba_odBoxOk 6
      ⟨1699, 1715, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_95 :
    b6as_00ba_odBoxOk 6
      ⟨1715, 1731, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_96 :
    b6as_00ba_odBoxOk 6
      ⟨1731, 1747, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_97 :
    b6as_00ba_odBoxOk 6
      ⟨1747, 1763, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_98 :
    b6as_00ba_odBoxOk 6
      ⟨1763, 1779, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_99 :
    b6as_00ba_odBoxOk 6
      ⟨1779, 1795, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_100 :
    b6as_00ba_odBoxOk 6
      ⟨1795, 1827, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_101 :
    b6as_00ba_odBoxOk 6
      ⟨1827, 1859, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_102 :
    b6as_00ba_odBoxOk 6
      ⟨1859, 1891, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_103 :
    b6as_00ba_odBoxOk 6
      ⟨1891, 1923, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_104 :
    b6as_00ba_odBoxOk 6
      ⟨1923, 1955, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_105 :
    b6as_00ba_odBoxOk 6
      ⟨1955, 1987, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_106 :
    b6as_00ba_odBoxOk 6
      ⟨1987, 2019, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_107 :
    b6as_00ba_odBoxOk 6
      ⟨2019, 2051, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_108 :
    b6as_00ba_odBoxOk 6
      ⟨2051, 2083, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_109 :
    b6as_00ba_odBoxOk 6
      ⟨2083, 2115, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_110 :
    b6as_00ba_odBoxOk 6
      ⟨2115, 2179, 128, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_111 :
    b6as_00ba_odBoxOk 6
      ⟨2179, 2243, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_112 :
    b6as_00ba_odBoxOk 6
      ⟨2243, 2307, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_113 :
    b6as_00ba_odBoxOk 6
      ⟨2307, 2371, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_114 :
    b6as_00ba_odBoxOk 6
      ⟨2371, 2435, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_115 :
    b6as_00ba_odBoxOk 6
      ⟨2435, 2499, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_116 :
    b6as_00ba_odBoxOk 6
      ⟨2499, 2563, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_117 :
    b6as_00ba_odBoxOk 6
      ⟨2563, 2627, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_118 :
    b6as_00ba_odBoxOk 6
      ⟨2627, 2691, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_119 :
    b6as_00ba_odBoxOk 6
      ⟨2691, 2755, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_120 :
    b6as_00ba_odBoxOk 6
      ⟨2755, 2819, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_121 :
    b6as_00ba_odBoxOk 6
      ⟨2819, 2883, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_122 :
    b6as_00ba_odBoxOk 6
      ⟨2883, 2947, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_123 :
    b6as_00ba_odBoxOk 6
      ⟨2947, 3075, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_124 :
    b6as_00ba_odBoxOk 6
      ⟨3075, 3203, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_125 :
    b6as_00ba_odBoxOk 6
      ⟨3203, 3331, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_126 :
    b6as_00ba_odBoxOk 6
      ⟨3331, 3459, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_127 :
    b6as_00ba_odBoxOk 6
      ⟨3459, 3587, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_128 :
    b6as_00ba_odBoxOk 6
      ⟨3587, 3715, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_129 :
    b6as_00ba_odBoxOk 6
      ⟨3715, 3843, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_130 :
    b6as_00ba_odBoxOk 6
      ⟨3843, 3971, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_131 :
    b6as_00ba_odBoxOk 6
      ⟨3971, 4099, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_132 :
    b6as_00ba_odBoxOk 6
      ⟨4099, 4227, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_133 :
    b6as_00ba_odBoxOk 6
      ⟨4227, 4355, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_134 :
    b6as_00ba_odBoxOk 6
      ⟨4355, 4483, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_135 :
    b6as_00ba_odBoxOk 6
      ⟨4483, 4611, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_136 :
    b6as_00ba_odBoxOk 6
      ⟨4611, 4739, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_137 :
    b6as_00ba_odBoxOk 6
      ⟨4739, 4995, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_138 :
    b6as_00ba_odBoxOk 6
      ⟨4995, 5251, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_139 :
    b6as_00ba_odBoxOk 6
      ⟨5251, 5507, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_140 :
    b6as_00ba_odBoxOk 6
      ⟨5507, 5763, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_141 :
    b6as_00ba_odBoxOk 6
      ⟨11526, 11907, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_142 :
    b6as_00ba_odBoxOk 6
      ⟨11907, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 6
      48 1
      1459 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 6
      48 1
      7 1 (b6as_00ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_59 <|
  hr
private theorem b6as_00ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 6
      48 1
      2755 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 6
      48 1
      1459 128 (b6as_00ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_119 <|
  hr
private theorem b6as_00ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 6
      48 1
      2755 128 b6as_00ba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_od6_142 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6as_00ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 6
      48 1
      7 1 b6as_00ba_od6_boxes = true :=
  b6as_00ba_od6_ok_s0 <|
  b6as_00ba_od6_ok_s1 <|
  b6as_00ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
