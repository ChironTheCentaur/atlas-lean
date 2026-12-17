/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH05Core

/-!
# Mixed Odd Chunk 8 for `[0.51735,0.5177]x[1.39725,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6sh_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_05_od8_0 :
    b6sh_05_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_1 :
    b6sh_05_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_2 :
    b6sh_05_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_3 :
    b6sh_05_odBoxOk 8
      ⟨75, 76, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_4 :
    b6sh_05_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_5 :
    b6sh_05_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_6 :
    b6sh_05_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_7 :
    b6sh_05_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_8 :
    b6sh_05_odBoxOk 8
      ⟨156, 157, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_9 :
    b6sh_05_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_10 :
    b6sh_05_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_11 :
    b6sh_05_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_12 :
    b6sh_05_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_13 :
    b6sh_05_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_14 :
    b6sh_05_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_15 :
    b6sh_05_odBoxOk 8
      ⟨320, 321, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_16 :
    b6sh_05_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_17 :
    b6sh_05_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_18 :
    b6sh_05_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_19 :
    b6sh_05_odBoxOk 8
      ⟨645, 646, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_20 :
    b6sh_05_odBoxOk 8
      ⟨1292, 1293, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_21 :
    b6sh_05_odBoxOk 8
      ⟨1293, 1294, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_22 :
    b6sh_05_odBoxOk 8
      ⟨1294, 1295, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_23 :
    b6sh_05_odBoxOk 8
      ⟨1295, 1296, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_24 :
    b6sh_05_odBoxOk 8
      ⟨1296, 1297, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_25 :
    b6sh_05_odBoxOk 8
      ⟨1297, 1298, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_26 :
    b6sh_05_odBoxOk 8
      ⟨1298, 1299, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_27 :
    b6sh_05_odBoxOk 8
      ⟨1299, 1300, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_28 :
    b6sh_05_odBoxOk 8
      ⟨1300, 1301, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_29 :
    b6sh_05_odBoxOk 8
      ⟨1301, 1303, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_30 :
    b6sh_05_odBoxOk 8
      ⟨1303, 1305, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_31 :
    b6sh_05_odBoxOk 8
      ⟨1305, 1307, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_32 :
    b6sh_05_odBoxOk 8
      ⟨1307, 1309, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_33 :
    b6sh_05_odBoxOk 8
      ⟨1309, 1311, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_34 :
    b6sh_05_odBoxOk 8
      ⟨1311, 1315, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_35 :
    b6sh_05_odBoxOk 8
      ⟨1315, 1319, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_36 :
    b6sh_05_odBoxOk 8
      ⟨1319, 1323, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_37 :
    b6sh_05_odBoxOk 8
      ⟨1323, 1327, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_38 :
    b6sh_05_odBoxOk 8
      ⟨1327, 1331, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_39 :
    b6sh_05_odBoxOk 8
      ⟨1331, 1335, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_40 :
    b6sh_05_odBoxOk 8
      ⟨1335, 1339, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_41 :
    b6sh_05_odBoxOk 8
      ⟨1339, 1347, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_42 :
    b6sh_05_odBoxOk 8
      ⟨1347, 1355, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_43 :
    b6sh_05_odBoxOk 8
      ⟨1355, 1363, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_44 :
    b6sh_05_odBoxOk 8
      ⟨1363, 1371, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_45 :
    b6sh_05_odBoxOk 8
      ⟨1371, 1379, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_46 :
    b6sh_05_odBoxOk 8
      ⟨1379, 1387, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_47 :
    b6sh_05_odBoxOk 8
      ⟨1387, 1395, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_48 :
    b6sh_05_odBoxOk 8
      ⟨1395, 1403, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_49 :
    b6sh_05_odBoxOk 8
      ⟨1403, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_50 :
    b6sh_05_odBoxOk 8
      ⟨1411, 1419, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_51 :
    b6sh_05_odBoxOk 8
      ⟨1419, 1427, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_52 :
    b6sh_05_odBoxOk 8
      ⟨1427, 1435, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_53 :
    b6sh_05_odBoxOk 8
      ⟨1435, 1443, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_54 :
    b6sh_05_odBoxOk 8
      ⟨1443, 1451, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_55 :
    b6sh_05_odBoxOk 8
      ⟨1451, 1459, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_56 :
    b6sh_05_odBoxOk 8
      ⟨1459, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_57 :
    b6sh_05_odBoxOk 8
      ⟨1467, 1483, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_58 :
    b6sh_05_odBoxOk 8
      ⟨1483, 1499, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_59 :
    b6sh_05_odBoxOk 8
      ⟨1499, 1515, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_60 :
    b6sh_05_odBoxOk 8
      ⟨1515, 1531, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_61 :
    b6sh_05_odBoxOk 8
      ⟨1531, 1547, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_62 :
    b6sh_05_odBoxOk 8
      ⟨1547, 1563, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_63 :
    b6sh_05_odBoxOk 8
      ⟨1563, 1579, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_64 :
    b6sh_05_odBoxOk 8
      ⟨1579, 1595, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_65 :
    b6sh_05_odBoxOk 8
      ⟨1595, 1611, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_66 :
    b6sh_05_odBoxOk 8
      ⟨1611, 1627, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_67 :
    b6sh_05_odBoxOk 8
      ⟨1627, 1643, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_68 :
    b6sh_05_odBoxOk 8
      ⟨1643, 1659, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_69 :
    b6sh_05_odBoxOk 8
      ⟨1659, 1675, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_70 :
    b6sh_05_odBoxOk 8
      ⟨1675, 1691, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_71 :
    b6sh_05_odBoxOk 8
      ⟨1691, 1707, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_72 :
    b6sh_05_odBoxOk 8
      ⟨1707, 1723, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_73 :
    b6sh_05_odBoxOk 8
      ⟨1723, 1739, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_74 :
    b6sh_05_odBoxOk 8
      ⟨1739, 1755, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_75 :
    b6sh_05_odBoxOk 8
      ⟨1755, 1771, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_76 :
    b6sh_05_odBoxOk 8
      ⟨1771, 1787, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_77 :
    b6sh_05_odBoxOk 8
      ⟨1787, 1803, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_78 :
    b6sh_05_odBoxOk 8
      ⟨1803, 1819, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_79 :
    b6sh_05_odBoxOk 8
      ⟨1819, 1835, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_80 :
    b6sh_05_odBoxOk 8
      ⟨1835, 1867, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_81 :
    b6sh_05_odBoxOk 8
      ⟨1867, 1899, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_82 :
    b6sh_05_odBoxOk 8
      ⟨1899, 1931, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_83 :
    b6sh_05_odBoxOk 8
      ⟨1931, 1963, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_84 :
    b6sh_05_odBoxOk 8
      ⟨1963, 1995, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_85 :
    b6sh_05_odBoxOk 8
      ⟨1995, 2027, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_86 :
    b6sh_05_odBoxOk 8
      ⟨2027, 2059, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_87 :
    b6sh_05_odBoxOk 8
      ⟨2059, 2091, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_88 :
    b6sh_05_odBoxOk 8
      ⟨2091, 2123, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_89 :
    b6sh_05_odBoxOk 8
      ⟨2123, 2155, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_90 :
    b6sh_05_odBoxOk 8
      ⟨2155, 2187, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_91 :
    b6sh_05_odBoxOk 8
      ⟨2187, 2219, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_92 :
    b6sh_05_odBoxOk 8
      ⟨2219, 2251, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_93 :
    b6sh_05_odBoxOk 8
      ⟨2251, 2315, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_94 :
    b6sh_05_odBoxOk 8
      ⟨2315, 2379, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_95 :
    b6sh_05_odBoxOk 8
      ⟨2379, 2443, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_96 :
    b6sh_05_odBoxOk 8
      ⟨2443, 2507, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_97 :
    b6sh_05_odBoxOk 8
      ⟨2507, 2571, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_98 :
    b6sh_05_odBoxOk 8
      ⟨2571, 2635, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_99 :
    b6sh_05_odBoxOk 8
      ⟨2635, 2699, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_100 :
    b6sh_05_odBoxOk 8
      ⟨2699, 2763, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_101 :
    b6sh_05_odBoxOk 8
      ⟨2763, 2827, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_102 :
    b6sh_05_odBoxOk 8
      ⟨2827, 2891, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_103 :
    b6sh_05_odBoxOk 8
      ⟨2891, 2955, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_104 :
    b6sh_05_odBoxOk 8
      ⟨2955, 3019, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_105 :
    b6sh_05_odBoxOk 8
      ⟨3019, 3083, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_106 :
    b6sh_05_odBoxOk 8
      ⟨3083, 3211, 128, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_107 :
    b6sh_05_odBoxOk 8
      ⟨3211, 3339, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_108 :
    b6sh_05_odBoxOk 8
      ⟨3339, 3467, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_109 :
    b6sh_05_odBoxOk 8
      ⟨3467, 3595, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_110 :
    b6sh_05_odBoxOk 8
      ⟨3595, 3723, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_111 :
    b6sh_05_odBoxOk 8
      ⟨3723, 3851, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_112 :
    b6sh_05_odBoxOk 8
      ⟨3851, 3979, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_113 :
    b6sh_05_odBoxOk 8
      ⟨3979, 4107, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_114 :
    b6sh_05_odBoxOk 8
      ⟨4107, 4235, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_115 :
    b6sh_05_odBoxOk 8
      ⟨4235, 4363, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_116 :
    b6sh_05_odBoxOk 8
      ⟨4363, 4491, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_117 :
    b6sh_05_odBoxOk 8
      ⟨4491, 4619, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_118 :
    b6sh_05_odBoxOk 8
      ⟨4619, 4747, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_119 :
    b6sh_05_odBoxOk 8
      ⟨4747, 4875, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_120 :
    b6sh_05_odBoxOk 8
      ⟨4875, 5003, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_121 :
    b6sh_05_odBoxOk 8
      ⟨5003, 5259, 128, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_122 :
    b6sh_05_odBoxOk 8
      ⟨5259, 5515, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_123 :
    b6sh_05_odBoxOk 8
      ⟨5515, 5771, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_124 :
    b6sh_05_odBoxOk 8
      ⟨11542, 11915, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_125 :
    b6sh_05_odBoxOk 8
      ⟨11915, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 8
      48 1
      1515 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 8
      48 1
      9 1 (b6sh_05_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_59 <|
  hr
private theorem b6sh_05_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 8
      48 1
      4875 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 8
      48 1
      1515 128 (b6sh_05_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_119 <|
  hr
private theorem b6sh_05_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 8
      48 1
      4875 128 b6sh_05_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od8_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_05_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 8
      48 1
      9 1 b6sh_05_od8_boxes = true :=
  b6sh_05_od8_ok_s0 <|
  b6sh_05_od8_ok_s1 <|
  b6sh_05_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
