/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06bbbCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.517]x[1.37725,1.3775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9sc_06bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06bbb_od8_0 :
    m9sc_06bbb_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_1 :
    m9sc_06bbb_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_2 :
    m9sc_06bbb_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_3 :
    m9sc_06bbb_odBoxOk 8
      ⟨75, 76, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_4 :
    m9sc_06bbb_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_5 :
    m9sc_06bbb_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_6 :
    m9sc_06bbb_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_7 :
    m9sc_06bbb_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_8 :
    m9sc_06bbb_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_9 :
    m9sc_06bbb_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_10 :
    m9sc_06bbb_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_11 :
    m9sc_06bbb_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_12 :
    m9sc_06bbb_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_13 :
    m9sc_06bbb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_14 :
    m9sc_06bbb_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_15 :
    m9sc_06bbb_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_16 :
    m9sc_06bbb_odBoxOk 8
      ⟨644, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_17 :
    m9sc_06bbb_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_18 :
    m9sc_06bbb_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_19 :
    m9sc_06bbb_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_20 :
    m9sc_06bbb_odBoxOk 8
      ⟨648, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_21 :
    m9sc_06bbb_odBoxOk 8
      ⟨649, 650, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_22 :
    m9sc_06bbb_odBoxOk 8
      ⟨1300, 1301, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_23 :
    m9sc_06bbb_odBoxOk 8
      ⟨1301, 1302, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_24 :
    m9sc_06bbb_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_25 :
    m9sc_06bbb_odBoxOk 8
      ⟨1303, 1304, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_26 :
    m9sc_06bbb_odBoxOk 8
      ⟨1304, 1305, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_27 :
    m9sc_06bbb_odBoxOk 8
      ⟨1305, 1307, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_28 :
    m9sc_06bbb_odBoxOk 8
      ⟨1307, 1309, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_29 :
    m9sc_06bbb_odBoxOk 8
      ⟨1309, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_30 :
    m9sc_06bbb_odBoxOk 8
      ⟨1311, 1313, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_31 :
    m9sc_06bbb_odBoxOk 8
      ⟨1313, 1315, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_32 :
    m9sc_06bbb_odBoxOk 8
      ⟨1315, 1319, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_33 :
    m9sc_06bbb_odBoxOk 8
      ⟨1319, 1323, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_34 :
    m9sc_06bbb_odBoxOk 8
      ⟨1323, 1327, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_35 :
    m9sc_06bbb_odBoxOk 8
      ⟨1327, 1331, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_36 :
    m9sc_06bbb_odBoxOk 8
      ⟨1331, 1335, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_37 :
    m9sc_06bbb_odBoxOk 8
      ⟨1335, 1339, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_38 :
    m9sc_06bbb_odBoxOk 8
      ⟨1339, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_39 :
    m9sc_06bbb_odBoxOk 8
      ⟨1343, 1351, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_40 :
    m9sc_06bbb_odBoxOk 8
      ⟨1351, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_41 :
    m9sc_06bbb_odBoxOk 8
      ⟨1359, 1367, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_42 :
    m9sc_06bbb_odBoxOk 8
      ⟨1367, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_43 :
    m9sc_06bbb_odBoxOk 8
      ⟨1375, 1383, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_44 :
    m9sc_06bbb_odBoxOk 8
      ⟨1383, 1391, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_45 :
    m9sc_06bbb_odBoxOk 8
      ⟨1391, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_46 :
    m9sc_06bbb_odBoxOk 8
      ⟨1399, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_47 :
    m9sc_06bbb_odBoxOk 8
      ⟨1407, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_48 :
    m9sc_06bbb_odBoxOk 8
      ⟨1415, 1423, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_49 :
    m9sc_06bbb_odBoxOk 8
      ⟨1423, 1439, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_50 :
    m9sc_06bbb_odBoxOk 8
      ⟨1439, 1455, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_51 :
    m9sc_06bbb_odBoxOk 8
      ⟨1455, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_52 :
    m9sc_06bbb_odBoxOk 8
      ⟨1471, 1487, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_53 :
    m9sc_06bbb_odBoxOk 8
      ⟨1487, 1503, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_54 :
    m9sc_06bbb_odBoxOk 8
      ⟨1503, 1519, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_55 :
    m9sc_06bbb_odBoxOk 8
      ⟨1519, 1535, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_56 :
    m9sc_06bbb_odBoxOk 8
      ⟨1535, 1551, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_57 :
    m9sc_06bbb_odBoxOk 8
      ⟨1551, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_58 :
    m9sc_06bbb_odBoxOk 8
      ⟨1567, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_59 :
    m9sc_06bbb_odBoxOk 8
      ⟨1583, 1599, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_60 :
    m9sc_06bbb_odBoxOk 8
      ⟨1599, 1615, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_61 :
    m9sc_06bbb_odBoxOk 8
      ⟨1615, 1631, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_62 :
    m9sc_06bbb_odBoxOk 8
      ⟨1631, 1647, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_63 :
    m9sc_06bbb_odBoxOk 8
      ⟨1647, 1663, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_64 :
    m9sc_06bbb_odBoxOk 8
      ⟨1663, 1679, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_65 :
    m9sc_06bbb_odBoxOk 8
      ⟨1679, 1711, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_66 :
    m9sc_06bbb_odBoxOk 8
      ⟨1711, 1743, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_67 :
    m9sc_06bbb_odBoxOk 8
      ⟨1743, 1775, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_68 :
    m9sc_06bbb_odBoxOk 8
      ⟨1775, 1807, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_69 :
    m9sc_06bbb_odBoxOk 8
      ⟨1807, 1839, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_70 :
    m9sc_06bbb_odBoxOk 8
      ⟨1839, 1871, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_71 :
    m9sc_06bbb_odBoxOk 8
      ⟨1871, 1903, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_72 :
    m9sc_06bbb_odBoxOk 8
      ⟨1903, 1935, 128, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_73 :
    m9sc_06bbb_odBoxOk 8
      ⟨1935, 1967, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_74 :
    m9sc_06bbb_odBoxOk 8
      ⟨1967, 1999, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_75 :
    m9sc_06bbb_odBoxOk 8
      ⟨1999, 2031, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_76 :
    m9sc_06bbb_odBoxOk 8
      ⟨2031, 2063, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_77 :
    m9sc_06bbb_odBoxOk 8
      ⟨2063, 2095, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_78 :
    m9sc_06bbb_odBoxOk 8
      ⟨2095, 2127, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_79 :
    m9sc_06bbb_odBoxOk 8
      ⟨2127, 2191, 128, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_80 :
    m9sc_06bbb_odBoxOk 8
      ⟨2191, 2255, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_81 :
    m9sc_06bbb_odBoxOk 8
      ⟨2255, 2319, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_82 :
    m9sc_06bbb_odBoxOk 8
      ⟨2319, 2383, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_83 :
    m9sc_06bbb_odBoxOk 8
      ⟨2383, 2447, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_84 :
    m9sc_06bbb_odBoxOk 8
      ⟨2447, 2511, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_85 :
    m9sc_06bbb_odBoxOk 8
      ⟨2511, 2575, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_86 :
    m9sc_06bbb_odBoxOk 8
      ⟨2575, 2639, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_87 :
    m9sc_06bbb_odBoxOk 8
      ⟨2639, 2703, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_88 :
    m9sc_06bbb_odBoxOk 8
      ⟨2703, 2767, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_89 :
    m9sc_06bbb_odBoxOk 8
      ⟨2767, 2831, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_90 :
    m9sc_06bbb_odBoxOk 8
      ⟨2831, 2895, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_91 :
    m9sc_06bbb_odBoxOk 8
      ⟨2895, 2959, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_92 :
    m9sc_06bbb_odBoxOk 8
      ⟨2959, 3087, 128, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_93 :
    m9sc_06bbb_odBoxOk 8
      ⟨3087, 3215, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_94 :
    m9sc_06bbb_odBoxOk 8
      ⟨3215, 3343, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_95 :
    m9sc_06bbb_odBoxOk 8
      ⟨3343, 3471, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_96 :
    m9sc_06bbb_odBoxOk 8
      ⟨3471, 3599, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_97 :
    m9sc_06bbb_odBoxOk 8
      ⟨3599, 3727, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_98 :
    m9sc_06bbb_odBoxOk 8
      ⟨3727, 3855, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_99 :
    m9sc_06bbb_odBoxOk 8
      ⟨3855, 3983, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_100 :
    m9sc_06bbb_odBoxOk 8
      ⟨3983, 4111, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_101 :
    m9sc_06bbb_odBoxOk 8
      ⟨4111, 4239, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_102 :
    m9sc_06bbb_odBoxOk 8
      ⟨4239, 4367, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_103 :
    m9sc_06bbb_odBoxOk 8
      ⟨4367, 4495, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_104 :
    m9sc_06bbb_odBoxOk 8
      ⟨4495, 4623, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_105 :
    m9sc_06bbb_odBoxOk 8
      ⟨4623, 4751, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_106 :
    m9sc_06bbb_odBoxOk 8
      ⟨4751, 5007, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_107 :
    m9sc_06bbb_odBoxOk 8
      ⟨5007, 5263, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_108 :
    m9sc_06bbb_odBoxOk 8
      ⟨5263, 5519, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_109 :
    m9sc_06bbb_odBoxOk 8
      ⟨5519, 5775, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_110 :
    m9sc_06bbb_odBoxOk 8
      ⟨11550, 11919, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_111 :
    m9sc_06bbb_odBoxOk 8
      ⟨11919, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbb_pPos m9sc_06bbb_pNeg m9sc_06bbb_pPosCol m9sc_06bbb_pNegCol
      2067 2068 5509 5510 4000 8
      48 1
      1599 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbb_pPos m9sc_06bbb_pNeg m9sc_06bbb_pPosCol m9sc_06bbb_pNegCol
      2067 2068 5509 5510 4000 8
      48 1
      9 1 (m9sc_06bbb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_59 <|
  hr
private theorem m9sc_06bbb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbb_pPos m9sc_06bbb_pNeg m9sc_06bbb_pPosCol m9sc_06bbb_pNegCol
      2067 2068 5509 5510 4000 8
      48 1
      1599 128 m9sc_06bbb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od8_111 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_06bbb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbb_pPos m9sc_06bbb_pNeg m9sc_06bbb_pPosCol m9sc_06bbb_pNegCol
      2067 2068 5509 5510 4000 8
      48 1
      9 1 m9sc_06bbb_od8_boxes = true :=
  m9sc_06bbb_od8_ok_s0 <|
  m9sc_06bbb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
