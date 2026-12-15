/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4CZ00Core

/-!
# Mixed Odd Chunk 8 for `[0.51735,0.5177]x[1.399,1.3991]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r4cz_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4cz_00_od8_0 :
    b6r4cz_00_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_1 :
    b6r4cz_00_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_2 :
    b6r4cz_00_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_3 :
    b6r4cz_00_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_4 :
    b6r4cz_00_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_5 :
    b6r4cz_00_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_6 :
    b6r4cz_00_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_7 :
    b6r4cz_00_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_8 :
    b6r4cz_00_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_9 :
    b6r4cz_00_odBoxOk 8
      ⟨155, 156, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_10 :
    b6r4cz_00_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_11 :
    b6r4cz_00_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_12 :
    b6r4cz_00_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_13 :
    b6r4cz_00_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_14 :
    b6r4cz_00_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_15 :
    b6r4cz_00_odBoxOk 8
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_16 :
    b6r4cz_00_odBoxOk 8
      ⟨318, 319, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_17 :
    b6r4cz_00_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_18 :
    b6r4cz_00_odBoxOk 8
      ⟨640, 641, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_19 :
    b6r4cz_00_odBoxOk 8
      ⟨641, 642, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_20 :
    b6r4cz_00_odBoxOk 8
      ⟨642, 643, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_21 :
    b6r4cz_00_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_22 :
    b6r4cz_00_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_23 :
    b6r4cz_00_odBoxOk 8
      ⟨645, 646, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_24 :
    b6r4cz_00_odBoxOk 8
      ⟨1292, 1293, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_25 :
    b6r4cz_00_odBoxOk 8
      ⟨1293, 1294, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_26 :
    b6r4cz_00_odBoxOk 8
      ⟨1294, 1295, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_27 :
    b6r4cz_00_odBoxOk 8
      ⟨1295, 1296, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_28 :
    b6r4cz_00_odBoxOk 8
      ⟨1296, 1297, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_29 :
    b6r4cz_00_odBoxOk 8
      ⟨1297, 1298, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_30 :
    b6r4cz_00_odBoxOk 8
      ⟨1298, 1299, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_31 :
    b6r4cz_00_odBoxOk 8
      ⟨1299, 1300, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_32 :
    b6r4cz_00_odBoxOk 8
      ⟨1300, 1301, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_33 :
    b6r4cz_00_odBoxOk 8
      ⟨1301, 1302, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_34 :
    b6r4cz_00_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_35 :
    b6r4cz_00_odBoxOk 8
      ⟨1303, 1305, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_36 :
    b6r4cz_00_odBoxOk 8
      ⟨1305, 1307, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_37 :
    b6r4cz_00_odBoxOk 8
      ⟨1307, 1309, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_38 :
    b6r4cz_00_odBoxOk 8
      ⟨1309, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_39 :
    b6r4cz_00_odBoxOk 8
      ⟨1311, 1313, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_40 :
    b6r4cz_00_odBoxOk 8
      ⟨1313, 1315, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_41 :
    b6r4cz_00_odBoxOk 8
      ⟨1315, 1319, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_42 :
    b6r4cz_00_odBoxOk 8
      ⟨1319, 1323, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_43 :
    b6r4cz_00_odBoxOk 8
      ⟨1323, 1327, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_44 :
    b6r4cz_00_odBoxOk 8
      ⟨1327, 1331, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_45 :
    b6r4cz_00_odBoxOk 8
      ⟨1331, 1335, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_46 :
    b6r4cz_00_odBoxOk 8
      ⟨1335, 1339, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_47 :
    b6r4cz_00_odBoxOk 8
      ⟨1339, 1343, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_48 :
    b6r4cz_00_odBoxOk 8
      ⟨1343, 1347, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_49 :
    b6r4cz_00_odBoxOk 8
      ⟨1347, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_50 :
    b6r4cz_00_odBoxOk 8
      ⟨1351, 1355, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_51 :
    b6r4cz_00_odBoxOk 8
      ⟨1355, 1363, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_52 :
    b6r4cz_00_odBoxOk 8
      ⟨1363, 1371, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_53 :
    b6r4cz_00_odBoxOk 8
      ⟨1371, 1379, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_54 :
    b6r4cz_00_odBoxOk 8
      ⟨1379, 1387, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_55 :
    b6r4cz_00_odBoxOk 8
      ⟨1387, 1395, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_56 :
    b6r4cz_00_odBoxOk 8
      ⟨1395, 1403, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_57 :
    b6r4cz_00_odBoxOk 8
      ⟨1403, 1411, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_58 :
    b6r4cz_00_odBoxOk 8
      ⟨1411, 1419, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_59 :
    b6r4cz_00_odBoxOk 8
      ⟨1419, 1427, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_60 :
    b6r4cz_00_odBoxOk 8
      ⟨1427, 1435, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_61 :
    b6r4cz_00_odBoxOk 8
      ⟨1435, 1443, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_62 :
    b6r4cz_00_odBoxOk 8
      ⟨1443, 1451, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_63 :
    b6r4cz_00_odBoxOk 8
      ⟨1451, 1459, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_64 :
    b6r4cz_00_odBoxOk 8
      ⟨1459, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_65 :
    b6r4cz_00_odBoxOk 8
      ⟨1467, 1475, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_66 :
    b6r4cz_00_odBoxOk 8
      ⟨1475, 1483, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_67 :
    b6r4cz_00_odBoxOk 8
      ⟨1483, 1491, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_68 :
    b6r4cz_00_odBoxOk 8
      ⟨1491, 1499, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_69 :
    b6r4cz_00_odBoxOk 8
      ⟨1499, 1507, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_70 :
    b6r4cz_00_odBoxOk 8
      ⟨1507, 1515, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_71 :
    b6r4cz_00_odBoxOk 8
      ⟨1515, 1523, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_72 :
    b6r4cz_00_odBoxOk 8
      ⟨1523, 1531, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_73 :
    b6r4cz_00_odBoxOk 8
      ⟨1531, 1539, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_74 :
    b6r4cz_00_odBoxOk 8
      ⟨1539, 1547, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_75 :
    b6r4cz_00_odBoxOk 8
      ⟨1547, 1555, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_76 :
    b6r4cz_00_odBoxOk 8
      ⟨1555, 1571, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_77 :
    b6r4cz_00_odBoxOk 8
      ⟨1571, 1587, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_78 :
    b6r4cz_00_odBoxOk 8
      ⟨1587, 1603, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_79 :
    b6r4cz_00_odBoxOk 8
      ⟨1603, 1619, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_80 :
    b6r4cz_00_odBoxOk 8
      ⟨1619, 1635, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_81 :
    b6r4cz_00_odBoxOk 8
      ⟨1635, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_82 :
    b6r4cz_00_odBoxOk 8
      ⟨1651, 1667, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_83 :
    b6r4cz_00_odBoxOk 8
      ⟨1667, 1683, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_84 :
    b6r4cz_00_odBoxOk 8
      ⟨1683, 1699, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_85 :
    b6r4cz_00_odBoxOk 8
      ⟨1699, 1715, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_86 :
    b6r4cz_00_odBoxOk 8
      ⟨1715, 1731, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_87 :
    b6r4cz_00_odBoxOk 8
      ⟨1731, 1747, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_88 :
    b6r4cz_00_odBoxOk 8
      ⟨1747, 1763, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_89 :
    b6r4cz_00_odBoxOk 8
      ⟨1763, 1779, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_90 :
    b6r4cz_00_odBoxOk 8
      ⟨1779, 1795, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_91 :
    b6r4cz_00_odBoxOk 8
      ⟨1795, 1811, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_92 :
    b6r4cz_00_odBoxOk 8
      ⟨1811, 1827, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_93 :
    b6r4cz_00_odBoxOk 8
      ⟨1827, 1843, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_94 :
    b6r4cz_00_odBoxOk 8
      ⟨1843, 1859, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_95 :
    b6r4cz_00_odBoxOk 8
      ⟨1859, 1891, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_96 :
    b6r4cz_00_odBoxOk 8
      ⟨1891, 1923, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_97 :
    b6r4cz_00_odBoxOk 8
      ⟨1923, 1955, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_98 :
    b6r4cz_00_odBoxOk 8
      ⟨1955, 1987, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_99 :
    b6r4cz_00_odBoxOk 8
      ⟨1987, 2019, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_100 :
    b6r4cz_00_odBoxOk 8
      ⟨2019, 2051, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_101 :
    b6r4cz_00_odBoxOk 8
      ⟨2051, 2083, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_102 :
    b6r4cz_00_odBoxOk 8
      ⟨2083, 2115, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_103 :
    b6r4cz_00_odBoxOk 8
      ⟨2115, 2147, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_104 :
    b6r4cz_00_odBoxOk 8
      ⟨2147, 2179, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_105 :
    b6r4cz_00_odBoxOk 8
      ⟨2179, 2211, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_106 :
    b6r4cz_00_odBoxOk 8
      ⟨2211, 2243, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_107 :
    b6r4cz_00_odBoxOk 8
      ⟨2243, 2275, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_108 :
    b6r4cz_00_odBoxOk 8
      ⟨2275, 2307, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_109 :
    b6r4cz_00_odBoxOk 8
      ⟨2307, 2371, 128, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_110 :
    b6r4cz_00_odBoxOk 8
      ⟨2371, 2435, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_111 :
    b6r4cz_00_odBoxOk 8
      ⟨2435, 2499, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_112 :
    b6r4cz_00_odBoxOk 8
      ⟨2499, 2563, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_113 :
    b6r4cz_00_odBoxOk 8
      ⟨2563, 2627, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_114 :
    b6r4cz_00_odBoxOk 8
      ⟨2627, 2691, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_115 :
    b6r4cz_00_odBoxOk 8
      ⟨2691, 2755, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_116 :
    b6r4cz_00_odBoxOk 8
      ⟨2755, 2819, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_117 :
    b6r4cz_00_odBoxOk 8
      ⟨2819, 2883, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_118 :
    b6r4cz_00_odBoxOk 8
      ⟨2883, 2947, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_119 :
    b6r4cz_00_odBoxOk 8
      ⟨2947, 3011, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_120 :
    b6r4cz_00_odBoxOk 8
      ⟨3011, 3075, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_121 :
    b6r4cz_00_odBoxOk 8
      ⟨3075, 3139, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_122 :
    b6r4cz_00_odBoxOk 8
      ⟨3139, 3203, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_123 :
    b6r4cz_00_odBoxOk 8
      ⟨3203, 3267, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_124 :
    b6r4cz_00_odBoxOk 8
      ⟨3267, 3395, 128, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_125 :
    b6r4cz_00_odBoxOk 8
      ⟨3395, 3523, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_126 :
    b6r4cz_00_odBoxOk 8
      ⟨3523, 3651, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_127 :
    b6r4cz_00_odBoxOk 8
      ⟨3651, 3779, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_128 :
    b6r4cz_00_odBoxOk 8
      ⟨3779, 3907, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_129 :
    b6r4cz_00_odBoxOk 8
      ⟨3907, 4035, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_130 :
    b6r4cz_00_odBoxOk 8
      ⟨4035, 4163, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_131 :
    b6r4cz_00_odBoxOk 8
      ⟨4163, 4291, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_132 :
    b6r4cz_00_odBoxOk 8
      ⟨4291, 4419, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_133 :
    b6r4cz_00_odBoxOk 8
      ⟨4419, 4547, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_134 :
    b6r4cz_00_odBoxOk 8
      ⟨4547, 4675, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_135 :
    b6r4cz_00_odBoxOk 8
      ⟨4675, 4803, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_136 :
    b6r4cz_00_odBoxOk 8
      ⟨4803, 4931, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_137 :
    b6r4cz_00_odBoxOk 8
      ⟨4931, 5059, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_138 :
    b6r4cz_00_odBoxOk 8
      ⟨5059, 5187, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_139 :
    b6r4cz_00_odBoxOk 8
      ⟨5187, 5315, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_140 :
    b6r4cz_00_odBoxOk 8
      ⟨5315, 5443, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_141 :
    b6r4cz_00_odBoxOk 8
      ⟨5443, 5699, 128, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_142 :
    b6r4cz_00_odBoxOk 8
      ⟨11398, 11843, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_143 :
    b6r4cz_00_odBoxOk 8
      ⟨11843, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 8
      48 1
      1427 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 8
      48 1
      9 1 (b6r4cz_00_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_59 <|
  hr
private theorem b6r4cz_00_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 8
      48 1
      3011 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 8
      48 1
      1427 128 (b6r4cz_00_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_119 <|
  hr
private theorem b6r4cz_00_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 8
      48 1
      3011 128 b6r4cz_00_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od8_143 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4cz_00_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 8
      48 1
      9 1 b6r4cz_00_od8_boxes = true :=
  b6r4cz_00_od8_ok_s0 <|
  b6r4cz_00_od8_ok_s1 <|
  b6r4cz_00_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
