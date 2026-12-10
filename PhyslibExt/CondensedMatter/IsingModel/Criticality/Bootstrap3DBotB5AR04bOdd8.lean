/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04bCore

/-!
# Mixed Odd Chunk 8 for `[0.5177,0.5184]x[1.381375,1.382083]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b5ar_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_04b_od8_0 :
    b5ar_04b_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_1 :
    b5ar_04b_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_2 :
    b5ar_04b_odBoxOk 8
      ⟨74, 75, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_3 :
    b5ar_04b_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_4 :
    b5ar_04b_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_5 :
    b5ar_04b_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_6 :
    b5ar_04b_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_7 :
    b5ar_04b_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_8 :
    b5ar_04b_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_9 :
    b5ar_04b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_10 :
    b5ar_04b_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_11 :
    b5ar_04b_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_12 :
    b5ar_04b_odBoxOk 8
      ⟨317, 318, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_13 :
    b5ar_04b_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_14 :
    b5ar_04b_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_15 :
    b5ar_04b_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_16 :
    b5ar_04b_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_17 :
    b5ar_04b_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_18 :
    b5ar_04b_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_19 :
    b5ar_04b_odBoxOk 8
      ⟨647, 648, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_20 :
    b5ar_04b_odBoxOk 8
      ⟨648, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_21 :
    b5ar_04b_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_22 :
    b5ar_04b_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_23 :
    b5ar_04b_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_24 :
    b5ar_04b_odBoxOk 8
      ⟨1304, 1305, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_25 :
    b5ar_04b_odBoxOk 8
      ⟨1305, 1306, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_26 :
    b5ar_04b_odBoxOk 8
      ⟨1306, 1307, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_27 :
    b5ar_04b_odBoxOk 8
      ⟨1307, 1308, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_28 :
    b5ar_04b_odBoxOk 8
      ⟨1308, 1309, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_29 :
    b5ar_04b_odBoxOk 8
      ⟨1309, 1310, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_30 :
    b5ar_04b_odBoxOk 8
      ⟨1310, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_31 :
    b5ar_04b_odBoxOk 8
      ⟨1311, 1312, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_32 :
    b5ar_04b_odBoxOk 8
      ⟨1312, 1313, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_33 :
    b5ar_04b_odBoxOk 8
      ⟨1313, 1315, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_34 :
    b5ar_04b_odBoxOk 8
      ⟨1315, 1317, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_35 :
    b5ar_04b_odBoxOk 8
      ⟨1317, 1319, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_36 :
    b5ar_04b_odBoxOk 8
      ⟨1319, 1321, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_37 :
    b5ar_04b_odBoxOk 8
      ⟨1321, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_38 :
    b5ar_04b_odBoxOk 8
      ⟨1323, 1325, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_39 :
    b5ar_04b_odBoxOk 8
      ⟨1325, 1329, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_40 :
    b5ar_04b_odBoxOk 8
      ⟨1329, 1333, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_41 :
    b5ar_04b_odBoxOk 8
      ⟨1333, 1337, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_42 :
    b5ar_04b_odBoxOk 8
      ⟨1337, 1341, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_43 :
    b5ar_04b_odBoxOk 8
      ⟨1341, 1345, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_44 :
    b5ar_04b_odBoxOk 8
      ⟨1345, 1349, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_45 :
    b5ar_04b_odBoxOk 8
      ⟨1349, 1353, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_46 :
    b5ar_04b_odBoxOk 8
      ⟨1353, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_47 :
    b5ar_04b_odBoxOk 8
      ⟨1357, 1365, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_48 :
    b5ar_04b_odBoxOk 8
      ⟨1365, 1373, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_49 :
    b5ar_04b_odBoxOk 8
      ⟨1373, 1381, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_50 :
    b5ar_04b_odBoxOk 8
      ⟨1381, 1389, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_51 :
    b5ar_04b_odBoxOk 8
      ⟨1389, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_52 :
    b5ar_04b_odBoxOk 8
      ⟨1397, 1405, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_53 :
    b5ar_04b_odBoxOk 8
      ⟨1405, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_54 :
    b5ar_04b_odBoxOk 8
      ⟨1413, 1421, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_55 :
    b5ar_04b_odBoxOk 8
      ⟨1421, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_56 :
    b5ar_04b_odBoxOk 8
      ⟨1429, 1437, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_57 :
    b5ar_04b_odBoxOk 8
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_58 :
    b5ar_04b_odBoxOk 8
      ⟨1445, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_59 :
    b5ar_04b_odBoxOk 8
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_60 :
    b5ar_04b_odBoxOk 8
      ⟨1461, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_61 :
    b5ar_04b_odBoxOk 8
      ⟨1469, 1485, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_62 :
    b5ar_04b_odBoxOk 8
      ⟨1485, 1501, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_63 :
    b5ar_04b_odBoxOk 8
      ⟨1501, 1517, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_64 :
    b5ar_04b_odBoxOk 8
      ⟨1517, 1533, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_65 :
    b5ar_04b_odBoxOk 8
      ⟨1533, 1549, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_66 :
    b5ar_04b_odBoxOk 8
      ⟨1549, 1565, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_67 :
    b5ar_04b_odBoxOk 8
      ⟨1565, 1581, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_68 :
    b5ar_04b_odBoxOk 8
      ⟨1581, 1597, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_69 :
    b5ar_04b_odBoxOk 8
      ⟨1597, 1613, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_70 :
    b5ar_04b_odBoxOk 8
      ⟨1613, 1629, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_71 :
    b5ar_04b_odBoxOk 8
      ⟨1629, 1645, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_72 :
    b5ar_04b_odBoxOk 8
      ⟨1645, 1661, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_73 :
    b5ar_04b_odBoxOk 8
      ⟨1661, 1677, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_74 :
    b5ar_04b_odBoxOk 8
      ⟨1677, 1693, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_75 :
    b5ar_04b_odBoxOk 8
      ⟨1693, 1709, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_76 :
    b5ar_04b_odBoxOk 8
      ⟨1709, 1725, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_77 :
    b5ar_04b_odBoxOk 8
      ⟨1725, 1741, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_78 :
    b5ar_04b_odBoxOk 8
      ⟨1741, 1757, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_79 :
    b5ar_04b_odBoxOk 8
      ⟨1757, 1773, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_80 :
    b5ar_04b_odBoxOk 8
      ⟨1773, 1789, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_81 :
    b5ar_04b_odBoxOk 8
      ⟨1789, 1805, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_82 :
    b5ar_04b_odBoxOk 8
      ⟨1805, 1821, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_83 :
    b5ar_04b_odBoxOk 8
      ⟨1821, 1837, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_84 :
    b5ar_04b_odBoxOk 8
      ⟨1837, 1853, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_85 :
    b5ar_04b_odBoxOk 8
      ⟨1853, 1869, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_86 :
    b5ar_04b_odBoxOk 8
      ⟨1869, 1901, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_87 :
    b5ar_04b_odBoxOk 8
      ⟨1901, 1933, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_88 :
    b5ar_04b_odBoxOk 8
      ⟨1933, 1965, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_89 :
    b5ar_04b_odBoxOk 8
      ⟨1965, 1997, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_90 :
    b5ar_04b_odBoxOk 8
      ⟨1997, 2029, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_91 :
    b5ar_04b_odBoxOk 8
      ⟨2029, 2061, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_92 :
    b5ar_04b_odBoxOk 8
      ⟨2061, 2093, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_93 :
    b5ar_04b_odBoxOk 8
      ⟨2093, 2125, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_94 :
    b5ar_04b_odBoxOk 8
      ⟨2125, 2157, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_95 :
    b5ar_04b_odBoxOk 8
      ⟨2157, 2189, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_96 :
    b5ar_04b_odBoxOk 8
      ⟨2189, 2221, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_97 :
    b5ar_04b_odBoxOk 8
      ⟨2221, 2253, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_98 :
    b5ar_04b_odBoxOk 8
      ⟨2253, 2285, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_99 :
    b5ar_04b_odBoxOk 8
      ⟨2285, 2317, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_100 :
    b5ar_04b_odBoxOk 8
      ⟨2317, 2349, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_101 :
    b5ar_04b_odBoxOk 8
      ⟨2349, 2381, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_102 :
    b5ar_04b_odBoxOk 8
      ⟨2381, 2413, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_103 :
    b5ar_04b_odBoxOk 8
      ⟨2413, 2445, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_104 :
    b5ar_04b_odBoxOk 8
      ⟨2445, 2477, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_105 :
    b5ar_04b_odBoxOk 8
      ⟨2477, 2509, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_106 :
    b5ar_04b_odBoxOk 8
      ⟨2509, 2573, 128, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_107 :
    b5ar_04b_odBoxOk 8
      ⟨2573, 2637, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_108 :
    b5ar_04b_odBoxOk 8
      ⟨2637, 2701, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_109 :
    b5ar_04b_odBoxOk 8
      ⟨2701, 2765, 128, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_110 :
    b5ar_04b_odBoxOk 8
      ⟨2765, 2829, 128, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_111 :
    b5ar_04b_odBoxOk 8
      ⟨2829, 2893, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_112 :
    b5ar_04b_odBoxOk 8
      ⟨2893, 2957, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_113 :
    b5ar_04b_odBoxOk 8
      ⟨2957, 3021, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_114 :
    b5ar_04b_odBoxOk 8
      ⟨3021, 3085, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_115 :
    b5ar_04b_odBoxOk 8
      ⟨3085, 3149, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_116 :
    b5ar_04b_odBoxOk 8
      ⟨3149, 3213, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_117 :
    b5ar_04b_odBoxOk 8
      ⟨3213, 3277, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_118 :
    b5ar_04b_odBoxOk 8
      ⟨3277, 3341, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_119 :
    b5ar_04b_odBoxOk 8
      ⟨3341, 3405, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_120 :
    b5ar_04b_odBoxOk 8
      ⟨3405, 3469, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_121 :
    b5ar_04b_odBoxOk 8
      ⟨3469, 3533, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_122 :
    b5ar_04b_odBoxOk 8
      ⟨3533, 3597, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_123 :
    b5ar_04b_odBoxOk 8
      ⟨3597, 3725, 128, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_124 :
    b5ar_04b_odBoxOk 8
      ⟨3725, 3853, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_125 :
    b5ar_04b_odBoxOk 8
      ⟨3853, 3981, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_126 :
    b5ar_04b_odBoxOk 8
      ⟨3981, 4109, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_127 :
    b5ar_04b_odBoxOk 8
      ⟨4109, 4237, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_128 :
    b5ar_04b_odBoxOk 8
      ⟨4237, 4365, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_129 :
    b5ar_04b_odBoxOk 8
      ⟨4365, 4493, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_130 :
    b5ar_04b_odBoxOk 8
      ⟨4493, 4621, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_131 :
    b5ar_04b_odBoxOk 8
      ⟨4621, 4749, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_132 :
    b5ar_04b_odBoxOk 8
      ⟨4749, 4877, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_133 :
    b5ar_04b_odBoxOk 8
      ⟨4877, 5005, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_134 :
    b5ar_04b_odBoxOk 8
      ⟨5005, 5133, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_135 :
    b5ar_04b_odBoxOk 8
      ⟨5133, 5261, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_136 :
    b5ar_04b_odBoxOk 8
      ⟨5261, 5389, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_137 :
    b5ar_04b_odBoxOk 8
      ⟨5389, 5517, 128, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_138 :
    b5ar_04b_odBoxOk 8
      ⟨5517, 5645, 128, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_139 :
    b5ar_04b_odBoxOk 8
      ⟨5645, 5901, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_140 :
    b5ar_04b_odBoxOk 8
      ⟨5901, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 8
      48 1
      1461 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 8
      48 1
      9 1 (b5ar_04b_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_59 <|
  hr
private theorem b5ar_04b_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 8
      48 1
      3405 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 8
      48 1
      1461 128 (b5ar_04b_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_119 <|
  hr
private theorem b5ar_04b_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 8
      48 1
      3405 128 b5ar_04b_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od8_140 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_04b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 8
      48 1
      9 1 b5ar_04b_od8_boxes = true :=
  b5ar_04b_od8_ok_s0 <|
  b5ar_04b_od8_ok_s1 <|
  b5ar_04b_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
