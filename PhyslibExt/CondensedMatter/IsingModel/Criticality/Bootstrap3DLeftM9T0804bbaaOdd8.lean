/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_od8_0 :
    m9t08_04bbaa_odBoxOk 8
      ⟨72, 73, 8, 51, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_1 :
    m9t08_04bbaa_odBoxOk 8
      ⟨73, 74, 8, 51, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_2 :
    m9t08_04bbaa_odBoxOk 8
      ⟨74, 75, 8, 51, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_3 :
    m9t08_04bbaa_odBoxOk 8
      ⟨150, 151, 16, 51, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_4 :
    m9t08_04bbaa_odBoxOk 8
      ⟨151, 152, 16, 51, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_5 :
    m9t08_04bbaa_odBoxOk 8
      ⟨152, 153, 16, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_6 :
    m9t08_04bbaa_odBoxOk 8
      ⟨153, 154, 16, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_7 :
    m9t08_04bbaa_odBoxOk 8
      ⟨154, 155, 16, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_8 :
    m9t08_04bbaa_odBoxOk 8
      ⟨310, 311, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_9 :
    m9t08_04bbaa_odBoxOk 8
      ⟨311, 312, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_10 :
    m9t08_04bbaa_odBoxOk 8
      ⟨312, 313, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_11 :
    m9t08_04bbaa_odBoxOk 8
      ⟨313, 314, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_12 :
    m9t08_04bbaa_odBoxOk 8
      ⟨314, 315, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_13 :
    m9t08_04bbaa_odBoxOk 8
      ⟨315, 316, 32, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_14 :
    m9t08_04bbaa_odBoxOk 8
      ⟨316, 317, 32, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_15 :
    m9t08_04bbaa_odBoxOk 8
      ⟨317, 318, 32, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_16 :
    m9t08_04bbaa_odBoxOk 8
      ⟨318, 319, 32, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_17 :
    m9t08_04bbaa_odBoxOk 8
      ⟨638, 639, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_18 :
    m9t08_04bbaa_odBoxOk 8
      ⟨639, 640, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_19 :
    m9t08_04bbaa_odBoxOk 8
      ⟨640, 641, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_20 :
    m9t08_04bbaa_odBoxOk 8
      ⟨641, 642, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_21 :
    m9t08_04bbaa_odBoxOk 8
      ⟨642, 643, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_22 :
    m9t08_04bbaa_odBoxOk 8
      ⟨643, 644, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_23 :
    m9t08_04bbaa_odBoxOk 8
      ⟨644, 645, 64, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_24 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1290, 1291, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_25 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1291, 1292, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_26 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1292, 1293, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_27 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1293, 1294, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_28 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1294, 1295, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_29 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1295, 1296, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_30 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1296, 1297, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_31 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1297, 1298, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_32 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1298, 1299, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_33 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1299, 1300, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_34 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1300, 1301, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_35 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1301, 1303, 128, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_36 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1303, 1305, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_37 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1305, 1307, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_38 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1307, 1309, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_39 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1309, 1311, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_40 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1311, 1313, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_41 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1313, 1315, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_42 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1315, 1317, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_43 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1317, 1321, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_44 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1321, 1325, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_45 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1325, 1329, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_46 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1329, 1333, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_47 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1333, 1337, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_48 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1337, 1341, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_49 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1341, 1345, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_50 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1345, 1349, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_51 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1349, 1353, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_52 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1353, 1357, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_53 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1357, 1361, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_54 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1361, 1365, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_55 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1365, 1373, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_56 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1373, 1381, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_57 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1381, 1389, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_58 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1389, 1397, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_59 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1397, 1405, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_60 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1405, 1413, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_61 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1413, 1421, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_62 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1421, 1429, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_63 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1429, 1437, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_64 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1437, 1445, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_65 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1445, 1453, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_66 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1453, 1461, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_67 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1461, 1469, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_68 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1469, 1477, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_69 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1477, 1485, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_70 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1485, 1493, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_71 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1493, 1501, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_72 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1501, 1509, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_73 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1509, 1517, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_74 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1517, 1525, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_75 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1525, 1533, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_76 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1533, 1541, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_77 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1541, 1557, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_78 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1557, 1573, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_79 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1573, 1589, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_80 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1589, 1605, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_81 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1605, 1621, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_82 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1621, 1637, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_83 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1637, 1653, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_84 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1653, 1669, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_85 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1669, 1685, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_86 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1685, 1701, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_87 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1701, 1717, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_88 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1717, 1733, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_89 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1733, 1749, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_90 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1749, 1765, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_91 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1765, 1781, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_92 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1781, 1797, 128, 47, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_93 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1797, 1813, 128, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_94 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1813, 1845, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_95 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1845, 1877, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_96 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1877, 1909, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_97 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1909, 1941, 128, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_98 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1941, 1973, 128, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_99 :
    m9t08_04bbaa_odBoxOk 8
      ⟨1973, 2005, 128, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_100 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2005, 2037, 128, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_101 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2037, 2069, 128, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_102 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2069, 2101, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_103 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2101, 2133, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_104 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2133, 2165, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_105 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2165, 2197, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_106 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2197, 2229, 128, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_107 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2229, 2261, 128, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_108 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2261, 2325, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_109 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2325, 2389, 128, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_110 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2389, 2453, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_111 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2453, 2517, 128, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_112 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2517, 2581, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_113 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2581, 2645, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_114 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2645, 2709, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_115 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2709, 2773, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_116 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2773, 2837, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_117 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2837, 2901, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_118 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2901, 2965, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_119 :
    m9t08_04bbaa_odBoxOk 8
      ⟨2965, 3029, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_120 :
    m9t08_04bbaa_odBoxOk 8
      ⟨3029, 3093, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_121 :
    m9t08_04bbaa_odBoxOk 8
      ⟨3093, 3157, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_122 :
    m9t08_04bbaa_odBoxOk 8
      ⟨3157, 3221, 128, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_123 :
    m9t08_04bbaa_odBoxOk 8
      ⟨3221, 3349, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_124 :
    m9t08_04bbaa_odBoxOk 8
      ⟨3349, 3477, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_125 :
    m9t08_04bbaa_odBoxOk 8
      ⟨3477, 3605, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_126 :
    m9t08_04bbaa_odBoxOk 8
      ⟨3605, 3733, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_127 :
    m9t08_04bbaa_odBoxOk 8
      ⟨3733, 3861, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_128 :
    m9t08_04bbaa_odBoxOk 8
      ⟨3861, 3989, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_129 :
    m9t08_04bbaa_odBoxOk 8
      ⟨3989, 4117, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_130 :
    m9t08_04bbaa_odBoxOk 8
      ⟨4117, 4245, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_131 :
    m9t08_04bbaa_odBoxOk 8
      ⟨4245, 4373, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_132 :
    m9t08_04bbaa_odBoxOk 8
      ⟨4373, 4501, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_133 :
    m9t08_04bbaa_odBoxOk 8
      ⟨4501, 4629, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_134 :
    m9t08_04bbaa_odBoxOk 8
      ⟨4629, 4757, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_135 :
    m9t08_04bbaa_odBoxOk 8
      ⟨4757, 4885, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_136 :
    m9t08_04bbaa_odBoxOk 8
      ⟨4885, 5013, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_137 :
    m9t08_04bbaa_odBoxOk 8
      ⟨5013, 5141, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_138 :
    m9t08_04bbaa_odBoxOk 8
      ⟨5141, 5269, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_139 :
    m9t08_04bbaa_odBoxOk 8
      ⟨5269, 5397, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_140 :
    m9t08_04bbaa_odBoxOk 8
      ⟨5397, 5653, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_141 :
    m9t08_04bbaa_odBoxOk 8
      ⟨5653, 5909, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_142 :
    m9t08_04bbaa_odBoxOk 8
      ⟨5909, 6165, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_143 :
    m9t08_04bbaa_odBoxOk 8
      ⟨6165, 6421, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_144 :
    m9t08_04bbaa_odBoxOk 8
      ⟨6421, 6677, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_145 :
    m9t08_04bbaa_odBoxOk 8
      ⟨6677, 6933, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_146 :
    m9t08_04bbaa_odBoxOk 8
      ⟨6933, 7189, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_147 :
    m9t08_04bbaa_odBoxOk 8
      ⟨14378, 14869, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_148 :
    m9t08_04bbaa_odBoxOk 8
      ⟨14869, 15360, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 8
      60 1
      1405 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 8
      60 1
      9 1 (m9t08_04bbaa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_59 <|
  hr
private theorem m9t08_04bbaa_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 8
      60 1
      3029 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 8
      60 1
      1405 128 (m9t08_04bbaa_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_119 <|
  hr
private theorem m9t08_04bbaa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 8
      60 1
      3029 128 m9t08_04bbaa_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od8_148 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_04bbaa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 8
      60 1
      9 1 m9t08_04bbaa_od8_boxes = true :=
  m9t08_04bbaa_od8_ok_s0 <|
  m9t08_04bbaa_od8_ok_s1 <|
  m9t08_04bbaa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
