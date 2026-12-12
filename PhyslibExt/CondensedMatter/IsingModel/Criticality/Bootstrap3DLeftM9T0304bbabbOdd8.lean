/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbabbCore

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.388125,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t03_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04bbabb_od8_0 :
    m9t03_04bbabb_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_1 :
    m9t03_04bbabb_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_2 :
    m9t03_04bbabb_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_3 :
    m9t03_04bbabb_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_4 :
    m9t03_04bbabb_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_5 :
    m9t03_04bbabb_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_6 :
    m9t03_04bbabb_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_7 :
    m9t03_04bbabb_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_8 :
    m9t03_04bbabb_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_9 :
    m9t03_04bbabb_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_10 :
    m9t03_04bbabb_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_11 :
    m9t03_04bbabb_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_12 :
    m9t03_04bbabb_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_13 :
    m9t03_04bbabb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_14 :
    m9t03_04bbabb_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_15 :
    m9t03_04bbabb_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_16 :
    m9t03_04bbabb_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_17 :
    m9t03_04bbabb_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_18 :
    m9t03_04bbabb_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_19 :
    m9t03_04bbabb_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_20 :
    m9t03_04bbabb_odBoxOk 8
      ⟨648, 649, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_21 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1298, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_22 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1299, 1300, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_23 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1300, 1301, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_24 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1301, 1302, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_25 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_26 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1303, 1304, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_27 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1304, 1305, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_28 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1305, 1307, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_29 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1307, 1309, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_30 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1309, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_31 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1311, 1313, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_32 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1313, 1317, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_33 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1317, 1321, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_34 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1321, 1325, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_35 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1325, 1329, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_36 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1329, 1333, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_37 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1333, 1337, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_38 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1337, 1341, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_39 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1341, 1349, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_40 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1349, 1357, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_41 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1357, 1365, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_42 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1365, 1373, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_43 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1373, 1381, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_44 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1381, 1389, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_45 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1389, 1397, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_46 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1397, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_47 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1405, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_48 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1413, 1421, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_49 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1421, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_50 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1429, 1445, 128, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_51 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1445, 1461, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_52 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1461, 1477, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_53 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1477, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_54 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1493, 1509, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_55 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1509, 1525, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_56 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1525, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_57 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1541, 1557, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_58 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1557, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_59 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1573, 1589, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_60 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1589, 1605, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_61 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1605, 1621, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_62 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1621, 1637, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_63 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1637, 1653, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_64 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1653, 1669, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_65 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1669, 1685, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_66 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1685, 1701, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_67 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1701, 1717, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_68 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1717, 1733, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_69 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1733, 1765, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_70 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1765, 1797, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_71 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1797, 1829, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_72 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1829, 1861, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_73 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1861, 1893, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_74 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1893, 1925, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_75 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1925, 1957, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_76 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1957, 1989, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_77 :
    m9t03_04bbabb_odBoxOk 8
      ⟨1989, 2021, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_78 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2021, 2053, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_79 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2053, 2085, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_80 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2085, 2117, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_81 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2117, 2149, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_82 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2149, 2213, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_83 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2213, 2277, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_84 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2277, 2341, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_85 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2341, 2405, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_86 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2405, 2469, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_87 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2469, 2533, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_88 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2533, 2597, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_89 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2597, 2661, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_90 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2661, 2725, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_91 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2725, 2789, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_92 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2789, 2853, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_93 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2853, 2917, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_94 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2917, 2981, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_95 :
    m9t03_04bbabb_odBoxOk 8
      ⟨2981, 3109, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_96 :
    m9t03_04bbabb_odBoxOk 8
      ⟨3109, 3237, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_97 :
    m9t03_04bbabb_odBoxOk 8
      ⟨3237, 3365, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_98 :
    m9t03_04bbabb_odBoxOk 8
      ⟨3365, 3493, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_99 :
    m9t03_04bbabb_odBoxOk 8
      ⟨3493, 3621, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_100 :
    m9t03_04bbabb_odBoxOk 8
      ⟨3621, 3749, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_101 :
    m9t03_04bbabb_odBoxOk 8
      ⟨3749, 3877, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_102 :
    m9t03_04bbabb_odBoxOk 8
      ⟨3877, 4005, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_103 :
    m9t03_04bbabb_odBoxOk 8
      ⟨4005, 4133, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_104 :
    m9t03_04bbabb_odBoxOk 8
      ⟨4133, 4261, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_105 :
    m9t03_04bbabb_odBoxOk 8
      ⟨4261, 4389, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_106 :
    m9t03_04bbabb_odBoxOk 8
      ⟨4389, 4517, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_107 :
    m9t03_04bbabb_odBoxOk 8
      ⟨4517, 4645, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_108 :
    m9t03_04bbabb_odBoxOk 8
      ⟨4645, 4773, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_109 :
    m9t03_04bbabb_odBoxOk 8
      ⟨4773, 5029, 128, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_110 :
    m9t03_04bbabb_odBoxOk 8
      ⟨5029, 5285, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_111 :
    m9t03_04bbabb_odBoxOk 8
      ⟨5285, 5541, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_112 :
    m9t03_04bbabb_odBoxOk 8
      ⟨5541, 5797, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_113 :
    m9t03_04bbabb_odBoxOk 8
      ⟨11594, 11941, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_114 :
    m9t03_04bbabb_odBoxOk 8
      ⟨11941, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 8
      48 1
      1589 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 8
      48 1
      9 1 (m9t03_04bbabb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_59 <|
  hr
private theorem m9t03_04bbabb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 8
      48 1
      1589 128 m9t03_04bbabb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od8_114 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t03_04bbabb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 8
      48 1
      9 1 m9t03_04bbabb_od8_boxes = true :=
  m9t03_04bbabb_od8_ok_s0 <|
  m9t03_04bbabb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
