/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04babCore

/-!
# Mixed Odd Chunk 8 for `[0.518225,0.5184]x[1.3835,1.383969]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b5bl_04bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04bab_od8_0 :
    b5bl_04bab_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_1 :
    b5bl_04bab_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_2 :
    b5bl_04bab_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_3 :
    b5bl_04bab_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_4 :
    b5bl_04bab_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_5 :
    b5bl_04bab_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_6 :
    b5bl_04bab_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_7 :
    b5bl_04bab_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_8 :
    b5bl_04bab_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_9 :
    b5bl_04bab_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_10 :
    b5bl_04bab_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_11 :
    b5bl_04bab_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_12 :
    b5bl_04bab_odBoxOk 8
      ⟨317, 318, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_13 :
    b5bl_04bab_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_14 :
    b5bl_04bab_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_15 :
    b5bl_04bab_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_16 :
    b5bl_04bab_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_17 :
    b5bl_04bab_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_18 :
    b5bl_04bab_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_19 :
    b5bl_04bab_odBoxOk 8
      ⟨647, 648, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_20 :
    b5bl_04bab_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_21 :
    b5bl_04bab_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_22 :
    b5bl_04bab_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_23 :
    b5bl_04bab_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_24 :
    b5bl_04bab_odBoxOk 8
      ⟨1303, 1304, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_25 :
    b5bl_04bab_odBoxOk 8
      ⟨1304, 1305, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_26 :
    b5bl_04bab_odBoxOk 8
      ⟨1305, 1306, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_27 :
    b5bl_04bab_odBoxOk 8
      ⟨1306, 1307, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_28 :
    b5bl_04bab_odBoxOk 8
      ⟨1307, 1308, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_29 :
    b5bl_04bab_odBoxOk 8
      ⟨1308, 1309, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_30 :
    b5bl_04bab_odBoxOk 8
      ⟨1309, 1310, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_31 :
    b5bl_04bab_odBoxOk 8
      ⟨1310, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_32 :
    b5bl_04bab_odBoxOk 8
      ⟨1311, 1312, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_33 :
    b5bl_04bab_odBoxOk 8
      ⟨1312, 1313, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_34 :
    b5bl_04bab_odBoxOk 8
      ⟨1313, 1315, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_35 :
    b5bl_04bab_odBoxOk 8
      ⟨1315, 1317, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_36 :
    b5bl_04bab_odBoxOk 8
      ⟨1317, 1319, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_37 :
    b5bl_04bab_odBoxOk 8
      ⟨1319, 1321, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_38 :
    b5bl_04bab_odBoxOk 8
      ⟨1321, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_39 :
    b5bl_04bab_odBoxOk 8
      ⟨1323, 1325, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_40 :
    b5bl_04bab_odBoxOk 8
      ⟨1325, 1329, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_41 :
    b5bl_04bab_odBoxOk 8
      ⟨1329, 1333, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_42 :
    b5bl_04bab_odBoxOk 8
      ⟨1333, 1337, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_43 :
    b5bl_04bab_odBoxOk 8
      ⟨1337, 1341, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_44 :
    b5bl_04bab_odBoxOk 8
      ⟨1341, 1345, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_45 :
    b5bl_04bab_odBoxOk 8
      ⟨1345, 1349, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_46 :
    b5bl_04bab_odBoxOk 8
      ⟨1349, 1353, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_47 :
    b5bl_04bab_odBoxOk 8
      ⟨1353, 1357, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_48 :
    b5bl_04bab_odBoxOk 8
      ⟨1357, 1365, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_49 :
    b5bl_04bab_odBoxOk 8
      ⟨1365, 1373, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_50 :
    b5bl_04bab_odBoxOk 8
      ⟨1373, 1381, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_51 :
    b5bl_04bab_odBoxOk 8
      ⟨1381, 1389, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_52 :
    b5bl_04bab_odBoxOk 8
      ⟨1389, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_53 :
    b5bl_04bab_odBoxOk 8
      ⟨1397, 1405, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_54 :
    b5bl_04bab_odBoxOk 8
      ⟨1405, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_55 :
    b5bl_04bab_odBoxOk 8
      ⟨1413, 1421, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_56 :
    b5bl_04bab_odBoxOk 8
      ⟨1421, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_57 :
    b5bl_04bab_odBoxOk 8
      ⟨1429, 1437, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_58 :
    b5bl_04bab_odBoxOk 8
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_59 :
    b5bl_04bab_odBoxOk 8
      ⟨1445, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_60 :
    b5bl_04bab_odBoxOk 8
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_61 :
    b5bl_04bab_odBoxOk 8
      ⟨1461, 1477, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_62 :
    b5bl_04bab_odBoxOk 8
      ⟨1477, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_63 :
    b5bl_04bab_odBoxOk 8
      ⟨1493, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_64 :
    b5bl_04bab_odBoxOk 8
      ⟨1509, 1525, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_65 :
    b5bl_04bab_odBoxOk 8
      ⟨1525, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_66 :
    b5bl_04bab_odBoxOk 8
      ⟨1541, 1557, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_67 :
    b5bl_04bab_odBoxOk 8
      ⟨1557, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_68 :
    b5bl_04bab_odBoxOk 8
      ⟨1573, 1589, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_69 :
    b5bl_04bab_odBoxOk 8
      ⟨1589, 1605, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_70 :
    b5bl_04bab_odBoxOk 8
      ⟨1605, 1621, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_71 :
    b5bl_04bab_odBoxOk 8
      ⟨1621, 1637, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_72 :
    b5bl_04bab_odBoxOk 8
      ⟨1637, 1653, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_73 :
    b5bl_04bab_odBoxOk 8
      ⟨1653, 1669, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_74 :
    b5bl_04bab_odBoxOk 8
      ⟨1669, 1685, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_75 :
    b5bl_04bab_odBoxOk 8
      ⟨1685, 1701, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_76 :
    b5bl_04bab_odBoxOk 8
      ⟨1701, 1717, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_77 :
    b5bl_04bab_odBoxOk 8
      ⟨1717, 1733, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_78 :
    b5bl_04bab_odBoxOk 8
      ⟨1733, 1749, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_79 :
    b5bl_04bab_odBoxOk 8
      ⟨1749, 1765, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_80 :
    b5bl_04bab_odBoxOk 8
      ⟨1765, 1781, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_81 :
    b5bl_04bab_odBoxOk 8
      ⟨1781, 1797, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_82 :
    b5bl_04bab_odBoxOk 8
      ⟨1797, 1829, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_83 :
    b5bl_04bab_odBoxOk 8
      ⟨1829, 1861, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_84 :
    b5bl_04bab_odBoxOk 8
      ⟨1861, 1893, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_85 :
    b5bl_04bab_odBoxOk 8
      ⟨1893, 1925, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_86 :
    b5bl_04bab_odBoxOk 8
      ⟨1925, 1957, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_87 :
    b5bl_04bab_odBoxOk 8
      ⟨1957, 1989, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_88 :
    b5bl_04bab_odBoxOk 8
      ⟨1989, 2021, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_89 :
    b5bl_04bab_odBoxOk 8
      ⟨2021, 2053, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_90 :
    b5bl_04bab_odBoxOk 8
      ⟨2053, 2085, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_91 :
    b5bl_04bab_odBoxOk 8
      ⟨2085, 2117, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_92 :
    b5bl_04bab_odBoxOk 8
      ⟨2117, 2149, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_93 :
    b5bl_04bab_odBoxOk 8
      ⟨2149, 2181, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_94 :
    b5bl_04bab_odBoxOk 8
      ⟨2181, 2213, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_95 :
    b5bl_04bab_odBoxOk 8
      ⟨2213, 2245, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_96 :
    b5bl_04bab_odBoxOk 8
      ⟨2245, 2277, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_97 :
    b5bl_04bab_odBoxOk 8
      ⟨2277, 2309, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_98 :
    b5bl_04bab_odBoxOk 8
      ⟨2309, 2341, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_99 :
    b5bl_04bab_odBoxOk 8
      ⟨2341, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_100 :
    b5bl_04bab_odBoxOk 8
      ⟨2373, 2405, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_101 :
    b5bl_04bab_odBoxOk 8
      ⟨2405, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_102 :
    b5bl_04bab_odBoxOk 8
      ⟨2437, 2501, 128, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_103 :
    b5bl_04bab_odBoxOk 8
      ⟨2501, 2565, 128, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_104 :
    b5bl_04bab_odBoxOk 8
      ⟨2565, 2629, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_105 :
    b5bl_04bab_odBoxOk 8
      ⟨2629, 2693, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_106 :
    b5bl_04bab_odBoxOk 8
      ⟨2693, 2757, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_107 :
    b5bl_04bab_odBoxOk 8
      ⟨2757, 2821, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_108 :
    b5bl_04bab_odBoxOk 8
      ⟨2821, 2885, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_109 :
    b5bl_04bab_odBoxOk 8
      ⟨2885, 2949, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_110 :
    b5bl_04bab_odBoxOk 8
      ⟨2949, 3013, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_111 :
    b5bl_04bab_odBoxOk 8
      ⟨3013, 3077, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_112 :
    b5bl_04bab_odBoxOk 8
      ⟨3077, 3141, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_113 :
    b5bl_04bab_odBoxOk 8
      ⟨3141, 3205, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_114 :
    b5bl_04bab_odBoxOk 8
      ⟨3205, 3269, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_115 :
    b5bl_04bab_odBoxOk 8
      ⟨3269, 3333, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_116 :
    b5bl_04bab_odBoxOk 8
      ⟨3333, 3397, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_117 :
    b5bl_04bab_odBoxOk 8
      ⟨3397, 3461, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_118 :
    b5bl_04bab_odBoxOk 8
      ⟨3461, 3525, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_119 :
    b5bl_04bab_odBoxOk 8
      ⟨3525, 3653, 128, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_120 :
    b5bl_04bab_odBoxOk 8
      ⟨3653, 3781, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_121 :
    b5bl_04bab_odBoxOk 8
      ⟨3781, 3909, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_122 :
    b5bl_04bab_odBoxOk 8
      ⟨3909, 4037, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_123 :
    b5bl_04bab_odBoxOk 8
      ⟨4037, 4165, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_124 :
    b5bl_04bab_odBoxOk 8
      ⟨4165, 4293, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_125 :
    b5bl_04bab_odBoxOk 8
      ⟨4293, 4421, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_126 :
    b5bl_04bab_odBoxOk 8
      ⟨4421, 4549, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_127 :
    b5bl_04bab_odBoxOk 8
      ⟨4549, 4677, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_128 :
    b5bl_04bab_odBoxOk 8
      ⟨4677, 4805, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_129 :
    b5bl_04bab_odBoxOk 8
      ⟨4805, 4933, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_130 :
    b5bl_04bab_odBoxOk 8
      ⟨4933, 5061, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_131 :
    b5bl_04bab_odBoxOk 8
      ⟨5061, 5189, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_132 :
    b5bl_04bab_odBoxOk 8
      ⟨5189, 5317, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_133 :
    b5bl_04bab_odBoxOk 8
      ⟨5317, 5445, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_134 :
    b5bl_04bab_odBoxOk 8
      ⟨5445, 5573, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_135 :
    b5bl_04bab_odBoxOk 8
      ⟨5573, 5701, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_136 :
    b5bl_04bab_odBoxOk 8
      ⟨5701, 5957, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_137 :
    b5bl_04bab_odBoxOk 8
      ⟨5957, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 8
      48 1
      1453 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 8
      48 1
      9 1 (b5bl_04bab_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_59 <|
  hr
private theorem b5bl_04bab_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 8
      48 1
      3653 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 8
      48 1
      1453 128 (b5bl_04bab_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_119 <|
  hr
private theorem b5bl_04bab_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 8
      48 1
      3653 128 b5bl_04bab_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od8_137 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_04bab_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 8
      48 1
      9 1 b5bl_04bab_od8_boxes = true :=
  b5bl_04bab_od8_ok_s0 <|
  b5bl_04bab_od8_ok_s1 <|
  b5bl_04bab_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
