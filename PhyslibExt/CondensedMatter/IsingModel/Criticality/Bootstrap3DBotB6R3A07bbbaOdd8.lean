/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbaCore

/-!
# Mixed Odd Chunk 8 for `[0.517613,0.517656]x[1.398875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r3a_07bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_07bbba_od8_0 :
    b6r3a_07bbba_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_1 :
    b6r3a_07bbba_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_2 :
    b6r3a_07bbba_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_3 :
    b6r3a_07bbba_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_4 :
    b6r3a_07bbba_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_5 :
    b6r3a_07bbba_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_6 :
    b6r3a_07bbba_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_7 :
    b6r3a_07bbba_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_8 :
    b6r3a_07bbba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_9 :
    b6r3a_07bbba_odBoxOk 8
      ⟨156, 157, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_10 :
    b6r3a_07bbba_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_11 :
    b6r3a_07bbba_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_12 :
    b6r3a_07bbba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_13 :
    b6r3a_07bbba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_14 :
    b6r3a_07bbba_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_15 :
    b6r3a_07bbba_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_16 :
    b6r3a_07bbba_odBoxOk 8
      ⟨320, 321, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_17 :
    b6r3a_07bbba_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_18 :
    b6r3a_07bbba_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_19 :
    b6r3a_07bbba_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_20 :
    b6r3a_07bbba_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_21 :
    b6r3a_07bbba_odBoxOk 8
      ⟨646, 647, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_22 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1294, 1295, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_23 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1295, 1296, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_24 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1296, 1297, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_25 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1297, 1298, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_26 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1298, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_27 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1299, 1300, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_28 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1300, 1301, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_29 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1301, 1303, 128, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_30 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1303, 1305, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_31 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1305, 1307, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_32 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1307, 1309, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_33 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1309, 1311, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_34 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1311, 1313, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_35 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1313, 1317, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_36 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1317, 1321, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_37 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1321, 1325, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_38 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1325, 1329, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_39 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1329, 1333, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_40 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1333, 1337, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_41 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1337, 1341, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_42 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1341, 1345, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_43 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1345, 1353, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_44 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1353, 1361, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_45 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1361, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_46 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1369, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_47 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1377, 1385, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_48 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1385, 1393, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_49 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1393, 1401, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_50 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1401, 1409, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_51 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1409, 1417, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_52 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1417, 1425, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_53 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1425, 1433, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_54 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1433, 1441, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_55 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1441, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_56 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1449, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_57 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1457, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_58 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1465, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_59 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1473, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_60 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1481, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_61 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1489, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_62 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1497, 1505, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_63 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1505, 1521, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_64 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1521, 1537, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_65 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1537, 1553, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_66 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1553, 1569, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_67 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1569, 1585, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_68 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1585, 1601, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_69 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1601, 1617, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_70 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1617, 1633, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_71 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1633, 1649, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_72 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1649, 1665, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_73 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1665, 1681, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_74 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1681, 1697, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_75 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1697, 1713, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_76 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1713, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_77 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1729, 1745, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_78 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1745, 1761, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_79 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1761, 1777, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_80 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1777, 1793, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_81 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1793, 1809, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_82 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1809, 1825, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_83 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1825, 1841, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_84 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1841, 1857, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_85 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1857, 1873, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_86 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1873, 1889, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_87 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1889, 1921, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_88 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1921, 1953, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_89 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1953, 1985, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_90 :
    b6r3a_07bbba_odBoxOk 8
      ⟨1985, 2017, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_91 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2017, 2049, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_92 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2049, 2081, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_93 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2081, 2113, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_94 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2113, 2145, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_95 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2145, 2177, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_96 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2177, 2209, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_97 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2209, 2241, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_98 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2241, 2273, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_99 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2273, 2305, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_100 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2305, 2337, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_101 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2337, 2401, 128, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_102 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2401, 2465, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_103 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2465, 2529, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_104 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2529, 2593, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_105 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2593, 2657, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_106 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2657, 2721, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_107 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2721, 2785, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_108 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2785, 2849, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_109 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2849, 2913, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_110 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2913, 2977, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_111 :
    b6r3a_07bbba_odBoxOk 8
      ⟨2977, 3041, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_112 :
    b6r3a_07bbba_odBoxOk 8
      ⟨3041, 3105, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_113 :
    b6r3a_07bbba_odBoxOk 8
      ⟨3105, 3169, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_114 :
    b6r3a_07bbba_odBoxOk 8
      ⟨3169, 3233, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_115 :
    b6r3a_07bbba_odBoxOk 8
      ⟨3233, 3361, 128, 23, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_116 :
    b6r3a_07bbba_odBoxOk 8
      ⟨3361, 3489, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_117 :
    b6r3a_07bbba_odBoxOk 8
      ⟨3489, 3617, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_118 :
    b6r3a_07bbba_odBoxOk 8
      ⟨3617, 3745, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_119 :
    b6r3a_07bbba_odBoxOk 8
      ⟨3745, 3873, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_120 :
    b6r3a_07bbba_odBoxOk 8
      ⟨3873, 4001, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_121 :
    b6r3a_07bbba_odBoxOk 8
      ⟨4001, 4129, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_122 :
    b6r3a_07bbba_odBoxOk 8
      ⟨4129, 4257, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_123 :
    b6r3a_07bbba_odBoxOk 8
      ⟨4257, 4385, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_124 :
    b6r3a_07bbba_odBoxOk 8
      ⟨4385, 4513, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_125 :
    b6r3a_07bbba_odBoxOk 8
      ⟨4513, 4641, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_126 :
    b6r3a_07bbba_odBoxOk 8
      ⟨4641, 4769, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_127 :
    b6r3a_07bbba_odBoxOk 8
      ⟨4769, 4897, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_128 :
    b6r3a_07bbba_odBoxOk 8
      ⟨4897, 5025, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_129 :
    b6r3a_07bbba_odBoxOk 8
      ⟨5025, 5153, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_130 :
    b6r3a_07bbba_odBoxOk 8
      ⟨5153, 5281, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_131 :
    b6r3a_07bbba_odBoxOk 8
      ⟨5281, 5409, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_132 :
    b6r3a_07bbba_odBoxOk 8
      ⟨5409, 5665, 128, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_133 :
    b6r3a_07bbba_odBoxOk 8
      ⟨11330, 11809, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_134 :
    b6r3a_07bbba_odBoxOk 8
      ⟨11809, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 8
      48 1
      1481 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 8
      48 1
      9 1 (b6r3a_07bbba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_59 <|
  hr
private theorem b6r3a_07bbba_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 8
      48 1
      3873 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 8
      48 1
      1481 128 (b6r3a_07bbba_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_119 <|
  hr
private theorem b6r3a_07bbba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 8
      48 1
      3873 128 b6r3a_07bbba_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od8_134 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_07bbba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 8
      48 1
      9 1 b6r3a_07bbba_od8_boxes = true :=
  b6r3a_07bbba_od8_ok_s0 <|
  b6r3a_07bbba_od8_ok_s1 <|
  b6r3a_07bbba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
