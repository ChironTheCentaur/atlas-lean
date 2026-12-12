/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbbCore

/-!
# Mixed Odd Chunk 8 for `[0.51805,0.5184]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b4_10bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbbb_od8_0 :
    b4_10bbbbb_odBoxOk 8
      ⟨72, 73, 8, 39, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_1 :
    b4_10bbbbb_odBoxOk 8
      ⟨73, 74, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_2 :
    b4_10bbbbb_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_3 :
    b4_10bbbbb_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_4 :
    b4_10bbbbb_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_5 :
    b4_10bbbbb_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_6 :
    b4_10bbbbb_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_7 :
    b4_10bbbbb_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_8 :
    b4_10bbbbb_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_9 :
    b4_10bbbbb_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_10 :
    b4_10bbbbb_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_11 :
    b4_10bbbbb_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_12 :
    b4_10bbbbb_odBoxOk 8
      ⟨318, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_13 :
    b4_10bbbbb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_14 :
    b4_10bbbbb_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_15 :
    b4_10bbbbb_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_16 :
    b4_10bbbbb_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_17 :
    b4_10bbbbb_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_18 :
    b4_10bbbbb_odBoxOk 8
      ⟨648, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_19 :
    b4_10bbbbb_odBoxOk 8
      ⟨649, 650, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_20 :
    b4_10bbbbb_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_21 :
    b4_10bbbbb_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_22 :
    b4_10bbbbb_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_23 :
    b4_10bbbbb_odBoxOk 8
      ⟨653, 654, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_24 :
    b4_10bbbbb_odBoxOk 8
      ⟨654, 655, 64, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_25 :
    b4_10bbbbb_odBoxOk 8
      ⟨1310, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_26 :
    b4_10bbbbb_odBoxOk 8
      ⟨1311, 1312, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_27 :
    b4_10bbbbb_odBoxOk 8
      ⟨1312, 1313, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_28 :
    b4_10bbbbb_odBoxOk 8
      ⟨1313, 1315, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_29 :
    b4_10bbbbb_odBoxOk 8
      ⟨1315, 1317, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_30 :
    b4_10bbbbb_odBoxOk 8
      ⟨1317, 1319, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_31 :
    b4_10bbbbb_odBoxOk 8
      ⟨1319, 1321, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_32 :
    b4_10bbbbb_odBoxOk 8
      ⟨1321, 1323, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_33 :
    b4_10bbbbb_odBoxOk 8
      ⟨1323, 1325, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_34 :
    b4_10bbbbb_odBoxOk 8
      ⟨1325, 1327, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_35 :
    b4_10bbbbb_odBoxOk 8
      ⟨1327, 1331, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_36 :
    b4_10bbbbb_odBoxOk 8
      ⟨1331, 1335, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_37 :
    b4_10bbbbb_odBoxOk 8
      ⟨1335, 1339, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_38 :
    b4_10bbbbb_odBoxOk 8
      ⟨1339, 1343, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_39 :
    b4_10bbbbb_odBoxOk 8
      ⟨1343, 1347, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_40 :
    b4_10bbbbb_odBoxOk 8
      ⟨1347, 1351, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_41 :
    b4_10bbbbb_odBoxOk 8
      ⟨1351, 1355, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_42 :
    b4_10bbbbb_odBoxOk 8
      ⟨1355, 1363, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_43 :
    b4_10bbbbb_odBoxOk 8
      ⟨1363, 1371, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_44 :
    b4_10bbbbb_odBoxOk 8
      ⟨1371, 1379, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_45 :
    b4_10bbbbb_odBoxOk 8
      ⟨1379, 1387, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_46 :
    b4_10bbbbb_odBoxOk 8
      ⟨1387, 1395, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_47 :
    b4_10bbbbb_odBoxOk 8
      ⟨1395, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_48 :
    b4_10bbbbb_odBoxOk 8
      ⟨1403, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_49 :
    b4_10bbbbb_odBoxOk 8
      ⟨1411, 1419, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_50 :
    b4_10bbbbb_odBoxOk 8
      ⟨1419, 1427, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_51 :
    b4_10bbbbb_odBoxOk 8
      ⟨1427, 1435, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_52 :
    b4_10bbbbb_odBoxOk 8
      ⟨1435, 1443, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_53 :
    b4_10bbbbb_odBoxOk 8
      ⟨1443, 1451, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_54 :
    b4_10bbbbb_odBoxOk 8
      ⟨1451, 1467, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_55 :
    b4_10bbbbb_odBoxOk 8
      ⟨1467, 1483, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_56 :
    b4_10bbbbb_odBoxOk 8
      ⟨1483, 1499, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_57 :
    b4_10bbbbb_odBoxOk 8
      ⟨1499, 1515, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_58 :
    b4_10bbbbb_odBoxOk 8
      ⟨1515, 1531, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_59 :
    b4_10bbbbb_odBoxOk 8
      ⟨1531, 1547, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_60 :
    b4_10bbbbb_odBoxOk 8
      ⟨1547, 1563, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_61 :
    b4_10bbbbb_odBoxOk 8
      ⟨1563, 1579, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_62 :
    b4_10bbbbb_odBoxOk 8
      ⟨1579, 1595, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_63 :
    b4_10bbbbb_odBoxOk 8
      ⟨1595, 1611, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_64 :
    b4_10bbbbb_odBoxOk 8
      ⟨1611, 1627, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_65 :
    b4_10bbbbb_odBoxOk 8
      ⟨1627, 1643, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_66 :
    b4_10bbbbb_odBoxOk 8
      ⟨1643, 1659, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_67 :
    b4_10bbbbb_odBoxOk 8
      ⟨1659, 1675, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_68 :
    b4_10bbbbb_odBoxOk 8
      ⟨1675, 1691, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_69 :
    b4_10bbbbb_odBoxOk 8
      ⟨1691, 1707, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_70 :
    b4_10bbbbb_odBoxOk 8
      ⟨1707, 1723, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_71 :
    b4_10bbbbb_odBoxOk 8
      ⟨1723, 1739, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_72 :
    b4_10bbbbb_odBoxOk 8
      ⟨1739, 1755, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_73 :
    b4_10bbbbb_odBoxOk 8
      ⟨1755, 1771, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_74 :
    b4_10bbbbb_odBoxOk 8
      ⟨1771, 1787, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_75 :
    b4_10bbbbb_odBoxOk 8
      ⟨1787, 1803, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_76 :
    b4_10bbbbb_odBoxOk 8
      ⟨1803, 1819, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_77 :
    b4_10bbbbb_odBoxOk 8
      ⟨1819, 1835, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_78 :
    b4_10bbbbb_odBoxOk 8
      ⟨1835, 1851, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_79 :
    b4_10bbbbb_odBoxOk 8
      ⟨1851, 1883, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_80 :
    b4_10bbbbb_odBoxOk 8
      ⟨1883, 1915, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_81 :
    b4_10bbbbb_odBoxOk 8
      ⟨1915, 1947, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_82 :
    b4_10bbbbb_odBoxOk 8
      ⟨1947, 1979, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_83 :
    b4_10bbbbb_odBoxOk 8
      ⟨1979, 2011, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_84 :
    b4_10bbbbb_odBoxOk 8
      ⟨2011, 2043, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_85 :
    b4_10bbbbb_odBoxOk 8
      ⟨2043, 2075, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_86 :
    b4_10bbbbb_odBoxOk 8
      ⟨2075, 2107, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_87 :
    b4_10bbbbb_odBoxOk 8
      ⟨2107, 2139, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_88 :
    b4_10bbbbb_odBoxOk 8
      ⟨2139, 2171, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_89 :
    b4_10bbbbb_odBoxOk 8
      ⟨2171, 2203, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_90 :
    b4_10bbbbb_odBoxOk 8
      ⟨2203, 2235, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_91 :
    b4_10bbbbb_odBoxOk 8
      ⟨2235, 2267, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_92 :
    b4_10bbbbb_odBoxOk 8
      ⟨2267, 2299, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_93 :
    b4_10bbbbb_odBoxOk 8
      ⟨2299, 2331, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_94 :
    b4_10bbbbb_odBoxOk 8
      ⟨2331, 2363, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_95 :
    b4_10bbbbb_odBoxOk 8
      ⟨2363, 2395, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_96 :
    b4_10bbbbb_odBoxOk 8
      ⟨2395, 2427, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_97 :
    b4_10bbbbb_odBoxOk 8
      ⟨2427, 2459, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_98 :
    b4_10bbbbb_odBoxOk 8
      ⟨2459, 2491, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_99 :
    b4_10bbbbb_odBoxOk 8
      ⟨2491, 2555, 128, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_100 :
    b4_10bbbbb_odBoxOk 8
      ⟨2555, 2619, 128, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_101 :
    b4_10bbbbb_odBoxOk 8
      ⟨2619, 2683, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_102 :
    b4_10bbbbb_odBoxOk 8
      ⟨2683, 2747, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_103 :
    b4_10bbbbb_odBoxOk 8
      ⟨2747, 2811, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_104 :
    b4_10bbbbb_odBoxOk 8
      ⟨2811, 2875, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_105 :
    b4_10bbbbb_odBoxOk 8
      ⟨2875, 2939, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_106 :
    b4_10bbbbb_odBoxOk 8
      ⟨2939, 3003, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_107 :
    b4_10bbbbb_odBoxOk 8
      ⟨3003, 3067, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_108 :
    b4_10bbbbb_odBoxOk 8
      ⟨3067, 3131, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_109 :
    b4_10bbbbb_odBoxOk 8
      ⟨3131, 3195, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_110 :
    b4_10bbbbb_odBoxOk 8
      ⟨3195, 3259, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_111 :
    b4_10bbbbb_odBoxOk 8
      ⟨3259, 3323, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_112 :
    b4_10bbbbb_odBoxOk 8
      ⟨3323, 3387, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_113 :
    b4_10bbbbb_odBoxOk 8
      ⟨3387, 3451, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_114 :
    b4_10bbbbb_odBoxOk 8
      ⟨3451, 3579, 128, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_115 :
    b4_10bbbbb_odBoxOk 8
      ⟨3579, 3707, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_116 :
    b4_10bbbbb_odBoxOk 8
      ⟨3707, 3835, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_117 :
    b4_10bbbbb_odBoxOk 8
      ⟨3835, 3963, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_118 :
    b4_10bbbbb_odBoxOk 8
      ⟨3963, 4091, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_119 :
    b4_10bbbbb_odBoxOk 8
      ⟨4091, 4219, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_120 :
    b4_10bbbbb_odBoxOk 8
      ⟨4219, 4347, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_121 :
    b4_10bbbbb_odBoxOk 8
      ⟨4347, 4475, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_122 :
    b4_10bbbbb_odBoxOk 8
      ⟨4475, 4603, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_123 :
    b4_10bbbbb_odBoxOk 8
      ⟨4603, 4731, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_124 :
    b4_10bbbbb_odBoxOk 8
      ⟨4731, 4859, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_125 :
    b4_10bbbbb_odBoxOk 8
      ⟨4859, 4987, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_126 :
    b4_10bbbbb_odBoxOk 8
      ⟨4987, 5115, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_127 :
    b4_10bbbbb_odBoxOk 8
      ⟨5115, 5243, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_128 :
    b4_10bbbbb_odBoxOk 8
      ⟨5243, 5371, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_129 :
    b4_10bbbbb_odBoxOk 8
      ⟨5371, 5627, 128, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_130 :
    b4_10bbbbb_odBoxOk 8
      ⟨5627, 5883, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_131 :
    b4_10bbbbb_odBoxOk 8
      ⟨5883, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 8
      48 1
      1547 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 8
      48 1
      9 1 (b4_10bbbbb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_59 <|
  hr
private theorem b4_10bbbbb_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 8
      48 1
      4219 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 8
      48 1
      1547 128 (b4_10bbbbb_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_119 <|
  hr
private theorem b4_10bbbbb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 8
      48 1
      4219 128 b4_10bbbbb_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od8_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbbbb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 8
      48 1
      9 1 b4_10bbbbb_od8_boxes = true :=
  b4_10bbbbb_od8_ok_s0 <|
  b4_10bbbbb_od8_ok_s1 <|
  b4_10bbbbb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
