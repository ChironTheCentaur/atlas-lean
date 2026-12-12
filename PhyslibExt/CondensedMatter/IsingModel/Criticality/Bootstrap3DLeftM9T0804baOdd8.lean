/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804baCore

/-!
# Mixed Odd Chunk 8 for `[0.5165,0.51675]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t08_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04ba_od8_0 :
    m9t08_04ba_odBoxOk 8
      ⟨72, 73, 8, 51, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_1 :
    m9t08_04ba_odBoxOk 8
      ⟨73, 74, 8, 51, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_2 :
    m9t08_04ba_odBoxOk 8
      ⟨74, 75, 8, 51, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_3 :
    m9t08_04ba_odBoxOk 8
      ⟨150, 151, 16, 51, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_4 :
    m9t08_04ba_odBoxOk 8
      ⟨151, 152, 16, 51, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_5 :
    m9t08_04ba_odBoxOk 8
      ⟨152, 153, 16, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_6 :
    m9t08_04ba_odBoxOk 8
      ⟨153, 154, 16, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_7 :
    m9t08_04ba_odBoxOk 8
      ⟨154, 155, 16, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_8 :
    m9t08_04ba_odBoxOk 8
      ⟨310, 311, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_9 :
    m9t08_04ba_odBoxOk 8
      ⟨311, 312, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_10 :
    m9t08_04ba_odBoxOk 8
      ⟨312, 313, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_11 :
    m9t08_04ba_odBoxOk 8
      ⟨313, 314, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_12 :
    m9t08_04ba_odBoxOk 8
      ⟨314, 315, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_13 :
    m9t08_04ba_odBoxOk 8
      ⟨315, 316, 32, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_14 :
    m9t08_04ba_odBoxOk 8
      ⟨316, 317, 32, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_15 :
    m9t08_04ba_odBoxOk 8
      ⟨317, 318, 32, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_16 :
    m9t08_04ba_odBoxOk 8
      ⟨318, 319, 32, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_17 :
    m9t08_04ba_odBoxOk 8
      ⟨638, 639, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_18 :
    m9t08_04ba_odBoxOk 8
      ⟨639, 640, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_19 :
    m9t08_04ba_odBoxOk 8
      ⟨640, 641, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_20 :
    m9t08_04ba_odBoxOk 8
      ⟨641, 642, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_21 :
    m9t08_04ba_odBoxOk 8
      ⟨642, 643, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_22 :
    m9t08_04ba_odBoxOk 8
      ⟨643, 644, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_23 :
    m9t08_04ba_odBoxOk 8
      ⟨644, 645, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_24 :
    m9t08_04ba_odBoxOk 8
      ⟨645, 646, 64, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_25 :
    m9t08_04ba_odBoxOk 8
      ⟨646, 647, 64, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_26 :
    m9t08_04ba_odBoxOk 8
      ⟨1294, 1295, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_27 :
    m9t08_04ba_odBoxOk 8
      ⟨1295, 1296, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_28 :
    m9t08_04ba_odBoxOk 8
      ⟨1296, 1297, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_29 :
    m9t08_04ba_odBoxOk 8
      ⟨1297, 1299, 128, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_30 :
    m9t08_04ba_odBoxOk 8
      ⟨1299, 1301, 128, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_31 :
    m9t08_04ba_odBoxOk 8
      ⟨1301, 1303, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_32 :
    m9t08_04ba_odBoxOk 8
      ⟨1303, 1305, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_33 :
    m9t08_04ba_odBoxOk 8
      ⟨1305, 1307, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_34 :
    m9t08_04ba_odBoxOk 8
      ⟨1307, 1309, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_35 :
    m9t08_04ba_odBoxOk 8
      ⟨1309, 1311, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_36 :
    m9t08_04ba_odBoxOk 8
      ⟨1311, 1313, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_37 :
    m9t08_04ba_odBoxOk 8
      ⟨1313, 1315, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_38 :
    m9t08_04ba_odBoxOk 8
      ⟨1315, 1319, 128, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_39 :
    m9t08_04ba_odBoxOk 8
      ⟨1319, 1323, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_40 :
    m9t08_04ba_odBoxOk 8
      ⟨1323, 1327, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_41 :
    m9t08_04ba_odBoxOk 8
      ⟨1327, 1331, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_42 :
    m9t08_04ba_odBoxOk 8
      ⟨1331, 1335, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_43 :
    m9t08_04ba_odBoxOk 8
      ⟨1335, 1339, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_44 :
    m9t08_04ba_odBoxOk 8
      ⟨1339, 1343, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_45 :
    m9t08_04ba_odBoxOk 8
      ⟨1343, 1347, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_46 :
    m9t08_04ba_odBoxOk 8
      ⟨1347, 1351, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_47 :
    m9t08_04ba_odBoxOk 8
      ⟨1351, 1355, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_48 :
    m9t08_04ba_odBoxOk 8
      ⟨1355, 1359, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_49 :
    m9t08_04ba_odBoxOk 8
      ⟨1359, 1363, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_50 :
    m9t08_04ba_odBoxOk 8
      ⟨1363, 1371, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_51 :
    m9t08_04ba_odBoxOk 8
      ⟨1371, 1379, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_52 :
    m9t08_04ba_odBoxOk 8
      ⟨1379, 1387, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_53 :
    m9t08_04ba_odBoxOk 8
      ⟨1387, 1395, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_54 :
    m9t08_04ba_odBoxOk 8
      ⟨1395, 1403, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_55 :
    m9t08_04ba_odBoxOk 8
      ⟨1403, 1411, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_56 :
    m9t08_04ba_odBoxOk 8
      ⟨1411, 1419, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_57 :
    m9t08_04ba_odBoxOk 8
      ⟨1419, 1427, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_58 :
    m9t08_04ba_odBoxOk 8
      ⟨1427, 1435, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_59 :
    m9t08_04ba_odBoxOk 8
      ⟨1435, 1443, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_60 :
    m9t08_04ba_odBoxOk 8
      ⟨1443, 1451, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_61 :
    m9t08_04ba_odBoxOk 8
      ⟨1451, 1459, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_62 :
    m9t08_04ba_odBoxOk 8
      ⟨1459, 1467, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_63 :
    m9t08_04ba_odBoxOk 8
      ⟨1467, 1475, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_64 :
    m9t08_04ba_odBoxOk 8
      ⟨1475, 1483, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_65 :
    m9t08_04ba_odBoxOk 8
      ⟨1483, 1491, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_66 :
    m9t08_04ba_odBoxOk 8
      ⟨1491, 1499, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_67 :
    m9t08_04ba_odBoxOk 8
      ⟨1499, 1507, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_68 :
    m9t08_04ba_odBoxOk 8
      ⟨1507, 1515, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_69 :
    m9t08_04ba_odBoxOk 8
      ⟨1515, 1523, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_70 :
    m9t08_04ba_odBoxOk 8
      ⟨1523, 1531, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_71 :
    m9t08_04ba_odBoxOk 8
      ⟨1531, 1539, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_72 :
    m9t08_04ba_odBoxOk 8
      ⟨1539, 1555, 128, 48, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_73 :
    m9t08_04ba_odBoxOk 8
      ⟨1555, 1571, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_74 :
    m9t08_04ba_odBoxOk 8
      ⟨1571, 1587, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_75 :
    m9t08_04ba_odBoxOk 8
      ⟨1587, 1603, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_76 :
    m9t08_04ba_odBoxOk 8
      ⟨1603, 1619, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_77 :
    m9t08_04ba_odBoxOk 8
      ⟨1619, 1635, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_78 :
    m9t08_04ba_odBoxOk 8
      ⟨1635, 1651, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_79 :
    m9t08_04ba_odBoxOk 8
      ⟨1651, 1667, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_80 :
    m9t08_04ba_odBoxOk 8
      ⟨1667, 1683, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_81 :
    m9t08_04ba_odBoxOk 8
      ⟨1683, 1699, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_82 :
    m9t08_04ba_odBoxOk 8
      ⟨1699, 1715, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_83 :
    m9t08_04ba_odBoxOk 8
      ⟨1715, 1731, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_84 :
    m9t08_04ba_odBoxOk 8
      ⟨1731, 1747, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_85 :
    m9t08_04ba_odBoxOk 8
      ⟨1747, 1763, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_86 :
    m9t08_04ba_odBoxOk 8
      ⟨1763, 1779, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_87 :
    m9t08_04ba_odBoxOk 8
      ⟨1779, 1795, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_88 :
    m9t08_04ba_odBoxOk 8
      ⟨1795, 1811, 128, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_89 :
    m9t08_04ba_odBoxOk 8
      ⟨1811, 1843, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_90 :
    m9t08_04ba_odBoxOk 8
      ⟨1843, 1875, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_91 :
    m9t08_04ba_odBoxOk 8
      ⟨1875, 1907, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_92 :
    m9t08_04ba_odBoxOk 8
      ⟨1907, 1939, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_93 :
    m9t08_04ba_odBoxOk 8
      ⟨1939, 1971, 128, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_94 :
    m9t08_04ba_odBoxOk 8
      ⟨1971, 2003, 128, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_95 :
    m9t08_04ba_odBoxOk 8
      ⟨2003, 2035, 128, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_96 :
    m9t08_04ba_odBoxOk 8
      ⟨2035, 2067, 128, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_97 :
    m9t08_04ba_odBoxOk 8
      ⟨2067, 2099, 128, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_98 :
    m9t08_04ba_odBoxOk 8
      ⟨2099, 2131, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_99 :
    m9t08_04ba_odBoxOk 8
      ⟨2131, 2163, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_100 :
    m9t08_04ba_odBoxOk 8
      ⟨2163, 2195, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_101 :
    m9t08_04ba_odBoxOk 8
      ⟨2195, 2227, 128, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_102 :
    m9t08_04ba_odBoxOk 8
      ⟨2227, 2259, 128, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_103 :
    m9t08_04ba_odBoxOk 8
      ⟨2259, 2323, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_104 :
    m9t08_04ba_odBoxOk 8
      ⟨2323, 2387, 128, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_105 :
    m9t08_04ba_odBoxOk 8
      ⟨2387, 2451, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_106 :
    m9t08_04ba_odBoxOk 8
      ⟨2451, 2515, 128, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_107 :
    m9t08_04ba_odBoxOk 8
      ⟨2515, 2579, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_108 :
    m9t08_04ba_odBoxOk 8
      ⟨2579, 2643, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_109 :
    m9t08_04ba_odBoxOk 8
      ⟨2643, 2707, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_110 :
    m9t08_04ba_odBoxOk 8
      ⟨2707, 2771, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_111 :
    m9t08_04ba_odBoxOk 8
      ⟨2771, 2835, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_112 :
    m9t08_04ba_odBoxOk 8
      ⟨2835, 2899, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_113 :
    m9t08_04ba_odBoxOk 8
      ⟨2899, 2963, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_114 :
    m9t08_04ba_odBoxOk 8
      ⟨2963, 3027, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_115 :
    m9t08_04ba_odBoxOk 8
      ⟨3027, 3091, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_116 :
    m9t08_04ba_odBoxOk 8
      ⟨3091, 3155, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_117 :
    m9t08_04ba_odBoxOk 8
      ⟨3155, 3219, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_118 :
    m9t08_04ba_odBoxOk 8
      ⟨3219, 3347, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_119 :
    m9t08_04ba_odBoxOk 8
      ⟨3347, 3475, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_120 :
    m9t08_04ba_odBoxOk 8
      ⟨3475, 3603, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_121 :
    m9t08_04ba_odBoxOk 8
      ⟨3603, 3731, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_122 :
    m9t08_04ba_odBoxOk 8
      ⟨3731, 3859, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_123 :
    m9t08_04ba_odBoxOk 8
      ⟨3859, 3987, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_124 :
    m9t08_04ba_odBoxOk 8
      ⟨3987, 4115, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_125 :
    m9t08_04ba_odBoxOk 8
      ⟨4115, 4243, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_126 :
    m9t08_04ba_odBoxOk 8
      ⟨4243, 4371, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_127 :
    m9t08_04ba_odBoxOk 8
      ⟨4371, 4499, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_128 :
    m9t08_04ba_odBoxOk 8
      ⟨4499, 4627, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_129 :
    m9t08_04ba_odBoxOk 8
      ⟨4627, 4755, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_130 :
    m9t08_04ba_odBoxOk 8
      ⟨4755, 4883, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_131 :
    m9t08_04ba_odBoxOk 8
      ⟨4883, 5011, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_132 :
    m9t08_04ba_odBoxOk 8
      ⟨5011, 5139, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_133 :
    m9t08_04ba_odBoxOk 8
      ⟨5139, 5267, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_134 :
    m9t08_04ba_odBoxOk 8
      ⟨5267, 5395, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_135 :
    m9t08_04ba_odBoxOk 8
      ⟨5395, 5651, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_136 :
    m9t08_04ba_odBoxOk 8
      ⟨5651, 5907, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_137 :
    m9t08_04ba_odBoxOk 8
      ⟨5907, 6163, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_138 :
    m9t08_04ba_odBoxOk 8
      ⟨6163, 6419, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_139 :
    m9t08_04ba_odBoxOk 8
      ⟨6419, 6675, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_140 :
    m9t08_04ba_odBoxOk 8
      ⟨6675, 6931, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_141 :
    m9t08_04ba_odBoxOk 8
      ⟨6931, 7187, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_142 :
    m9t08_04ba_odBoxOk 8
      ⟨14374, 14867, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_143 :
    m9t08_04ba_odBoxOk 8
      ⟨14867, 15360, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 8
      60 1
      1443 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 8
      60 1
      9 1 (m9t08_04ba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_59 <|
  hr
private theorem m9t08_04ba_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 8
      60 1
      3475 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 8
      60 1
      1443 128 (m9t08_04ba_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_119 <|
  hr
private theorem m9t08_04ba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 8
      60 1
      3475 128 m9t08_04ba_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_od8_143 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_04ba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_pPos m9t08_04ba_pNeg m9t08_04ba_pPosCol m9t08_04ba_pNegCol
      2066 2067 5592 5594 4000 8
      60 1
      9 1 m9t08_04ba_od8_boxes = true :=
  m9t08_04ba_od8_ok_s0 <|
  m9t08_04ba_od8_ok_s1 <|
  m9t08_04ba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
