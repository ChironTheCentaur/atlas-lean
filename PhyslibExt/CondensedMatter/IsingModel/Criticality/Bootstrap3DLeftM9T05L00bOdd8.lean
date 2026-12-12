/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T05L00bCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.517]x[1.39225,1.3925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t05l_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05l_00b_od8_0 :
    m9t05l_00b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_1 :
    m9t05l_00b_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_2 :
    m9t05l_00b_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_3 :
    m9t05l_00b_odBoxOk 8
      ⟨75, 76, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_4 :
    m9t05l_00b_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_5 :
    m9t05l_00b_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_6 :
    m9t05l_00b_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_7 :
    m9t05l_00b_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_8 :
    m9t05l_00b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_9 :
    m9t05l_00b_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_10 :
    m9t05l_00b_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_11 :
    m9t05l_00b_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_12 :
    m9t05l_00b_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_13 :
    m9t05l_00b_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_14 :
    m9t05l_00b_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_15 :
    m9t05l_00b_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_16 :
    m9t05l_00b_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_17 :
    m9t05l_00b_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_18 :
    m9t05l_00b_odBoxOk 8
      ⟨647, 648, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_19 :
    m9t05l_00b_odBoxOk 8
      ⟨1296, 1297, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_20 :
    m9t05l_00b_odBoxOk 8
      ⟨1297, 1298, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_21 :
    m9t05l_00b_odBoxOk 8
      ⟨1298, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_22 :
    m9t05l_00b_odBoxOk 8
      ⟨1299, 1301, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_23 :
    m9t05l_00b_odBoxOk 8
      ⟨1301, 1303, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_24 :
    m9t05l_00b_odBoxOk 8
      ⟨1303, 1305, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_25 :
    m9t05l_00b_odBoxOk 8
      ⟨1305, 1307, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_26 :
    m9t05l_00b_odBoxOk 8
      ⟨1307, 1311, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_27 :
    m9t05l_00b_odBoxOk 8
      ⟨1311, 1315, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_28 :
    m9t05l_00b_odBoxOk 8
      ⟨1315, 1319, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_29 :
    m9t05l_00b_odBoxOk 8
      ⟨1319, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_30 :
    m9t05l_00b_odBoxOk 8
      ⟨1323, 1327, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_31 :
    m9t05l_00b_odBoxOk 8
      ⟨1327, 1335, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_32 :
    m9t05l_00b_odBoxOk 8
      ⟨1335, 1343, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_33 :
    m9t05l_00b_odBoxOk 8
      ⟨1343, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_34 :
    m9t05l_00b_odBoxOk 8
      ⟨1351, 1359, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_35 :
    m9t05l_00b_odBoxOk 8
      ⟨1359, 1367, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_36 :
    m9t05l_00b_odBoxOk 8
      ⟨1367, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_37 :
    m9t05l_00b_odBoxOk 8
      ⟨1375, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_38 :
    m9t05l_00b_odBoxOk 8
      ⟨1383, 1391, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_39 :
    m9t05l_00b_odBoxOk 8
      ⟨1391, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_40 :
    m9t05l_00b_odBoxOk 8
      ⟨1399, 1415, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_41 :
    m9t05l_00b_odBoxOk 8
      ⟨1415, 1431, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_42 :
    m9t05l_00b_odBoxOk 8
      ⟨1431, 1447, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_43 :
    m9t05l_00b_odBoxOk 8
      ⟨1447, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_44 :
    m9t05l_00b_odBoxOk 8
      ⟨1463, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_45 :
    m9t05l_00b_odBoxOk 8
      ⟨1479, 1495, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_46 :
    m9t05l_00b_odBoxOk 8
      ⟨1495, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_47 :
    m9t05l_00b_odBoxOk 8
      ⟨1511, 1527, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_48 :
    m9t05l_00b_odBoxOk 8
      ⟨1527, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_49 :
    m9t05l_00b_odBoxOk 8
      ⟨1543, 1559, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_50 :
    m9t05l_00b_odBoxOk 8
      ⟨1559, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_51 :
    m9t05l_00b_odBoxOk 8
      ⟨1575, 1591, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_52 :
    m9t05l_00b_odBoxOk 8
      ⟨1591, 1607, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_53 :
    m9t05l_00b_odBoxOk 8
      ⟨1607, 1623, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_54 :
    m9t05l_00b_odBoxOk 8
      ⟨1623, 1639, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_55 :
    m9t05l_00b_odBoxOk 8
      ⟨1639, 1655, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_56 :
    m9t05l_00b_odBoxOk 8
      ⟨1655, 1671, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_57 :
    m9t05l_00b_odBoxOk 8
      ⟨1671, 1687, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_58 :
    m9t05l_00b_odBoxOk 8
      ⟨1687, 1703, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_59 :
    m9t05l_00b_odBoxOk 8
      ⟨1703, 1719, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_60 :
    m9t05l_00b_odBoxOk 8
      ⟨1719, 1735, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_61 :
    m9t05l_00b_odBoxOk 8
      ⟨1735, 1751, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_62 :
    m9t05l_00b_odBoxOk 8
      ⟨1751, 1767, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_63 :
    m9t05l_00b_odBoxOk 8
      ⟨1767, 1783, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_64 :
    m9t05l_00b_odBoxOk 8
      ⟨1783, 1799, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_65 :
    m9t05l_00b_odBoxOk 8
      ⟨1799, 1815, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_66 :
    m9t05l_00b_odBoxOk 8
      ⟨1815, 1831, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_67 :
    m9t05l_00b_odBoxOk 8
      ⟨1831, 1847, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_68 :
    m9t05l_00b_odBoxOk 8
      ⟨1847, 1879, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_69 :
    m9t05l_00b_odBoxOk 8
      ⟨1879, 1911, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_70 :
    m9t05l_00b_odBoxOk 8
      ⟨1911, 1943, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_71 :
    m9t05l_00b_odBoxOk 8
      ⟨1943, 1975, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_72 :
    m9t05l_00b_odBoxOk 8
      ⟨1975, 2007, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_73 :
    m9t05l_00b_odBoxOk 8
      ⟨2007, 2039, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_74 :
    m9t05l_00b_odBoxOk 8
      ⟨2039, 2071, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_75 :
    m9t05l_00b_odBoxOk 8
      ⟨2071, 2103, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_76 :
    m9t05l_00b_odBoxOk 8
      ⟨2103, 2135, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_77 :
    m9t05l_00b_odBoxOk 8
      ⟨2135, 2167, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_78 :
    m9t05l_00b_odBoxOk 8
      ⟨2167, 2199, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_79 :
    m9t05l_00b_odBoxOk 8
      ⟨2199, 2263, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_80 :
    m9t05l_00b_odBoxOk 8
      ⟨2263, 2327, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_81 :
    m9t05l_00b_odBoxOk 8
      ⟨2327, 2391, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_82 :
    m9t05l_00b_odBoxOk 8
      ⟨2391, 2455, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_83 :
    m9t05l_00b_odBoxOk 8
      ⟨2455, 2519, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_84 :
    m9t05l_00b_odBoxOk 8
      ⟨2519, 2583, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_85 :
    m9t05l_00b_odBoxOk 8
      ⟨2583, 2647, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_86 :
    m9t05l_00b_odBoxOk 8
      ⟨2647, 2711, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_87 :
    m9t05l_00b_odBoxOk 8
      ⟨2711, 2775, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_88 :
    m9t05l_00b_odBoxOk 8
      ⟨2775, 2839, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_89 :
    m9t05l_00b_odBoxOk 8
      ⟨2839, 2903, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_90 :
    m9t05l_00b_odBoxOk 8
      ⟨2903, 3031, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_91 :
    m9t05l_00b_odBoxOk 8
      ⟨3031, 3159, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_92 :
    m9t05l_00b_odBoxOk 8
      ⟨3159, 3287, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_93 :
    m9t05l_00b_odBoxOk 8
      ⟨3287, 3415, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_94 :
    m9t05l_00b_odBoxOk 8
      ⟨3415, 3543, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_95 :
    m9t05l_00b_odBoxOk 8
      ⟨3543, 3671, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_96 :
    m9t05l_00b_odBoxOk 8
      ⟨3671, 3799, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_97 :
    m9t05l_00b_odBoxOk 8
      ⟨3799, 3927, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_98 :
    m9t05l_00b_odBoxOk 8
      ⟨3927, 4055, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_99 :
    m9t05l_00b_odBoxOk 8
      ⟨4055, 4183, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_100 :
    m9t05l_00b_odBoxOk 8
      ⟨4183, 4311, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_101 :
    m9t05l_00b_odBoxOk 8
      ⟨4311, 4439, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_102 :
    m9t05l_00b_odBoxOk 8
      ⟨4439, 4567, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_103 :
    m9t05l_00b_odBoxOk 8
      ⟨4567, 4823, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_104 :
    m9t05l_00b_odBoxOk 8
      ⟨4823, 5079, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_105 :
    m9t05l_00b_odBoxOk 8
      ⟨5079, 5335, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_106 :
    m9t05l_00b_odBoxOk 8
      ⟨5335, 5591, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_107 :
    m9t05l_00b_odBoxOk 8
      ⟨5591, 5847, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_108 :
    m9t05l_00b_odBoxOk 8
      ⟨5847, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05l_00b_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 8
      48 1
      1719 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 8
      48 1
      9 1 (m9t05l_00b_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_59 <|
  hr
private theorem m9t05l_00b_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 8
      48 1
      1719 128 m9t05l_00b_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05l_00b_od8_108 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05l_00b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05l_00b_pPos m9t05l_00b_pNeg m9t05l_00b_pPosCol m9t05l_00b_pNegCol
      2067 2068 5569 5570 4000 8
      48 1
      9 1 m9t05l_00b_od8_boxes = true :=
  m9t05l_00b_od8_ok_s0 <|
  m9t05l_00b_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
