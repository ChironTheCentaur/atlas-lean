/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T10Z00Core

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.402,1.40225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t10z_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10z_00_od8_0 :
    m9t10z_00_odBoxOk 8
      ⟨144, 145, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_1 :
    m9t10z_00_odBoxOk 8
      ⟨145, 146, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_2 :
    m9t10z_00_odBoxOk 8
      ⟨146, 147, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_3 :
    m9t10z_00_odBoxOk 8
      ⟨147, 148, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_4 :
    m9t10z_00_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_5 :
    m9t10z_00_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_6 :
    m9t10z_00_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_7 :
    m9t10z_00_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_8 :
    m9t10z_00_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_9 :
    m9t10z_00_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_10 :
    m9t10z_00_odBoxOk 8
      ⟨308, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_11 :
    m9t10z_00_odBoxOk 8
      ⟨309, 310, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_12 :
    m9t10z_00_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_13 :
    m9t10z_00_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_14 :
    m9t10z_00_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_15 :
    m9t10z_00_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_16 :
    m9t10z_00_odBoxOk 8
      ⟨314, 315, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_17 :
    m9t10z_00_odBoxOk 8
      ⟨315, 316, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_18 :
    m9t10z_00_odBoxOk 8
      ⟨316, 317, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_19 :
    m9t10z_00_odBoxOk 8
      ⟨634, 635, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_20 :
    m9t10z_00_odBoxOk 8
      ⟨635, 636, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_21 :
    m9t10z_00_odBoxOk 8
      ⟨636, 637, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_22 :
    m9t10z_00_odBoxOk 8
      ⟨637, 638, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_23 :
    m9t10z_00_odBoxOk 8
      ⟨638, 639, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_24 :
    m9t10z_00_odBoxOk 8
      ⟨639, 640, 64, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_25 :
    m9t10z_00_odBoxOk 8
      ⟨1280, 1281, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_26 :
    m9t10z_00_odBoxOk 8
      ⟨1281, 1282, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_27 :
    m9t10z_00_odBoxOk 8
      ⟨1282, 1283, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_28 :
    m9t10z_00_odBoxOk 8
      ⟨1283, 1284, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_29 :
    m9t10z_00_odBoxOk 8
      ⟨1284, 1285, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_30 :
    m9t10z_00_odBoxOk 8
      ⟨1285, 1286, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_31 :
    m9t10z_00_odBoxOk 8
      ⟨1286, 1287, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_32 :
    m9t10z_00_odBoxOk 8
      ⟨1287, 1288, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_33 :
    m9t10z_00_odBoxOk 8
      ⟨1288, 1289, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_34 :
    m9t10z_00_odBoxOk 8
      ⟨1289, 1291, 128, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_35 :
    m9t10z_00_odBoxOk 8
      ⟨1291, 1293, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_36 :
    m9t10z_00_odBoxOk 8
      ⟨1293, 1295, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_37 :
    m9t10z_00_odBoxOk 8
      ⟨1295, 1297, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_38 :
    m9t10z_00_odBoxOk 8
      ⟨1297, 1299, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_39 :
    m9t10z_00_odBoxOk 8
      ⟨1299, 1301, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_40 :
    m9t10z_00_odBoxOk 8
      ⟨1301, 1303, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_41 :
    m9t10z_00_odBoxOk 8
      ⟨1303, 1307, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_42 :
    m9t10z_00_odBoxOk 8
      ⟨1307, 1311, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_43 :
    m9t10z_00_odBoxOk 8
      ⟨1311, 1315, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_44 :
    m9t10z_00_odBoxOk 8
      ⟨1315, 1319, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_45 :
    m9t10z_00_odBoxOk 8
      ⟨1319, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_46 :
    m9t10z_00_odBoxOk 8
      ⟨1323, 1327, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_47 :
    m9t10z_00_odBoxOk 8
      ⟨1327, 1331, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_48 :
    m9t10z_00_odBoxOk 8
      ⟨1331, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_49 :
    m9t10z_00_odBoxOk 8
      ⟨1335, 1343, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_50 :
    m9t10z_00_odBoxOk 8
      ⟨1343, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_51 :
    m9t10z_00_odBoxOk 8
      ⟨1351, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_52 :
    m9t10z_00_odBoxOk 8
      ⟨1359, 1367, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_53 :
    m9t10z_00_odBoxOk 8
      ⟨1367, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_54 :
    m9t10z_00_odBoxOk 8
      ⟨1375, 1383, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_55 :
    m9t10z_00_odBoxOk 8
      ⟨1383, 1391, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_56 :
    m9t10z_00_odBoxOk 8
      ⟨1391, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_57 :
    m9t10z_00_odBoxOk 8
      ⟨1399, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_58 :
    m9t10z_00_odBoxOk 8
      ⟨1407, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_59 :
    m9t10z_00_odBoxOk 8
      ⟨1415, 1423, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_60 :
    m9t10z_00_odBoxOk 8
      ⟨1423, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_61 :
    m9t10z_00_odBoxOk 8
      ⟨1431, 1447, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_62 :
    m9t10z_00_odBoxOk 8
      ⟨1447, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_63 :
    m9t10z_00_odBoxOk 8
      ⟨1463, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_64 :
    m9t10z_00_odBoxOk 8
      ⟨1479, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_65 :
    m9t10z_00_odBoxOk 8
      ⟨1495, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_66 :
    m9t10z_00_odBoxOk 8
      ⟨1511, 1527, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_67 :
    m9t10z_00_odBoxOk 8
      ⟨1527, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_68 :
    m9t10z_00_odBoxOk 8
      ⟨1543, 1559, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_69 :
    m9t10z_00_odBoxOk 8
      ⟨1559, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_70 :
    m9t10z_00_odBoxOk 8
      ⟨1575, 1591, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_71 :
    m9t10z_00_odBoxOk 8
      ⟨1591, 1607, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_72 :
    m9t10z_00_odBoxOk 8
      ⟨1607, 1623, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_73 :
    m9t10z_00_odBoxOk 8
      ⟨1623, 1639, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_74 :
    m9t10z_00_odBoxOk 8
      ⟨1639, 1655, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_75 :
    m9t10z_00_odBoxOk 8
      ⟨1655, 1687, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_76 :
    m9t10z_00_odBoxOk 8
      ⟨1687, 1719, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_77 :
    m9t10z_00_odBoxOk 8
      ⟨1719, 1751, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_78 :
    m9t10z_00_odBoxOk 8
      ⟨1751, 1783, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_79 :
    m9t10z_00_odBoxOk 8
      ⟨1783, 1815, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_80 :
    m9t10z_00_odBoxOk 8
      ⟨1815, 1847, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_81 :
    m9t10z_00_odBoxOk 8
      ⟨1847, 1879, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_82 :
    m9t10z_00_odBoxOk 8
      ⟨1879, 1911, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_83 :
    m9t10z_00_odBoxOk 8
      ⟨1911, 1943, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_84 :
    m9t10z_00_odBoxOk 8
      ⟨1943, 1975, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_85 :
    m9t10z_00_odBoxOk 8
      ⟨1975, 2007, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_86 :
    m9t10z_00_odBoxOk 8
      ⟨2007, 2039, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_87 :
    m9t10z_00_odBoxOk 8
      ⟨2039, 2071, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_88 :
    m9t10z_00_odBoxOk 8
      ⟨2071, 2135, 128, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_89 :
    m9t10z_00_odBoxOk 8
      ⟨2135, 2199, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_90 :
    m9t10z_00_odBoxOk 8
      ⟨2199, 2263, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_91 :
    m9t10z_00_odBoxOk 8
      ⟨2263, 2327, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_92 :
    m9t10z_00_odBoxOk 8
      ⟨2327, 2391, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_93 :
    m9t10z_00_odBoxOk 8
      ⟨2391, 2455, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_94 :
    m9t10z_00_odBoxOk 8
      ⟨2455, 2519, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_95 :
    m9t10z_00_odBoxOk 8
      ⟨2519, 2583, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_96 :
    m9t10z_00_odBoxOk 8
      ⟨2583, 2647, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_97 :
    m9t10z_00_odBoxOk 8
      ⟨2647, 2711, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_98 :
    m9t10z_00_odBoxOk 8
      ⟨2711, 2775, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_99 :
    m9t10z_00_odBoxOk 8
      ⟨2775, 2839, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_100 :
    m9t10z_00_odBoxOk 8
      ⟨2839, 2903, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_101 :
    m9t10z_00_odBoxOk 8
      ⟨2903, 2967, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_102 :
    m9t10z_00_odBoxOk 8
      ⟨2967, 3095, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_103 :
    m9t10z_00_odBoxOk 8
      ⟨3095, 3223, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_104 :
    m9t10z_00_odBoxOk 8
      ⟨3223, 3351, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_105 :
    m9t10z_00_odBoxOk 8
      ⟨3351, 3479, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_106 :
    m9t10z_00_odBoxOk 8
      ⟨3479, 3607, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_107 :
    m9t10z_00_odBoxOk 8
      ⟨3607, 3735, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_108 :
    m9t10z_00_odBoxOk 8
      ⟨3735, 3863, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_109 :
    m9t10z_00_odBoxOk 8
      ⟨3863, 3991, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_110 :
    m9t10z_00_odBoxOk 8
      ⟨3991, 4119, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_111 :
    m9t10z_00_odBoxOk 8
      ⟨4119, 4247, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_112 :
    m9t10z_00_odBoxOk 8
      ⟨4247, 4375, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_113 :
    m9t10z_00_odBoxOk 8
      ⟨4375, 4503, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_114 :
    m9t10z_00_odBoxOk 8
      ⟨4503, 4631, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_115 :
    m9t10z_00_odBoxOk 8
      ⟨4631, 4759, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_116 :
    m9t10z_00_odBoxOk 8
      ⟨4759, 4887, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_117 :
    m9t10z_00_odBoxOk 8
      ⟨4887, 5143, 128, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_118 :
    m9t10z_00_odBoxOk 8
      ⟨5143, 5399, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_119 :
    m9t10z_00_odBoxOk 8
      ⟨5399, 5655, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_120 :
    m9t10z_00_odBoxOk 8
      ⟨11310, 11799, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_121 :
    m9t10z_00_odBoxOk 8
      ⟨11799, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 8
      48 1
      1423 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 8
      48 1
      9 1 (m9t10z_00_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_59 <|
  hr
private theorem m9t10z_00_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 8
      48 1
      5655 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 8
      48 1
      1423 128 (m9t10z_00_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_119 <|
  hr
private theorem m9t10z_00_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 8
      48 1
      5655 128 m9t10z_00_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od8_121 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10z_00_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 8
      48 1
      9 1 m9t10z_00_od8_boxes = true :=
  m9t10z_00_od8_ok_s0 <|
  m9t10z_00_od8_ok_s1 <|
  m9t10z_00_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
