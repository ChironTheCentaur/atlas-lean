/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18abaCore

/-!
# Mixed Even Chunk 2 for `[0.51125,0.512]x[1.24,1.24125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m5b_18aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18aba_ev4_0 :
    m5b_18aba_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_1 :
    m5b_18aba_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_2 :
    m5b_18aba_evBoxOk 4 ⟨1283, 1287, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_3 :
    m5b_18aba_evBoxOk 4 ⟨1287, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_4 :
    m5b_18aba_evBoxOk 4 ⟨1295, 1303, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_5 :
    m5b_18aba_evBoxOk 4 ⟨1303, 1307, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_6 :
    m5b_18aba_evBoxOk 4 ⟨1307, 1311, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_7 :
    m5b_18aba_evBoxOk 4 ⟨1311, 1315, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_8 :
    m5b_18aba_evBoxOk 4 ⟨1315, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_9 :
    m5b_18aba_evBoxOk 4 ⟨1319, 1323, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_10 :
    m5b_18aba_evBoxOk 4 ⟨1323, 1327, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_11 :
    m5b_18aba_evBoxOk 4 ⟨1327, 1331, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_12 :
    m5b_18aba_evBoxOk 4 ⟨1331, 1333, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_13 :
    m5b_18aba_evBoxOk 4 ⟨1333, 1335, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_14 :
    m5b_18aba_evBoxOk 4 ⟨1335, 1337, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_15 :
    m5b_18aba_evBoxOk 4 ⟨1337, 1339, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_16 :
    m5b_18aba_evBoxOk 4 ⟨1339, 1341, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_17 :
    m5b_18aba_evBoxOk 4 ⟨1341, 1343, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_18 :
    m5b_18aba_evBoxOk 4 ⟨1343, 1345, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_19 :
    m5b_18aba_evBoxOk 4 ⟨1345, 1347, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_20 :
    m5b_18aba_evBoxOk 4 ⟨1347, 1349, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_21 :
    m5b_18aba_evBoxOk 4 ⟨1349, 1353, 256, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_22 :
    m5b_18aba_evBoxOk 4 ⟨1353, 1357, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_23 :
    m5b_18aba_evBoxOk 4 ⟨1357, 1361, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_24 :
    m5b_18aba_evBoxOk 4 ⟨1361, 1365, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_25 :
    m5b_18aba_evBoxOk 4 ⟨1365, 1369, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_26 :
    m5b_18aba_evBoxOk 4 ⟨1369, 1373, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_27 :
    m5b_18aba_evBoxOk 4 ⟨1373, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_28 :
    m5b_18aba_evBoxOk 4 ⟨1377, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_29 :
    m5b_18aba_evBoxOk 4 ⟨1381, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_30 :
    m5b_18aba_evBoxOk 4 ⟨1385, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_31 :
    m5b_18aba_evBoxOk 4 ⟨1393, 1401, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_32 :
    m5b_18aba_evBoxOk 4 ⟨1401, 1409, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_33 :
    m5b_18aba_evBoxOk 4 ⟨1409, 1417, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_34 :
    m5b_18aba_evBoxOk 4 ⟨1417, 1425, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_35 :
    m5b_18aba_evBoxOk 4 ⟨1425, 1433, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_36 :
    m5b_18aba_evBoxOk 4 ⟨1433, 1441, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_37 :
    m5b_18aba_evBoxOk 4 ⟨1441, 1449, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_38 :
    m5b_18aba_evBoxOk 4 ⟨1449, 1457, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_39 :
    m5b_18aba_evBoxOk 4 ⟨1457, 1465, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_40 :
    m5b_18aba_evBoxOk 4 ⟨1465, 1473, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_41 :
    m5b_18aba_evBoxOk 4 ⟨1473, 1481, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_42 :
    m5b_18aba_evBoxOk 4 ⟨1481, 1489, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_43 :
    m5b_18aba_evBoxOk 4 ⟨1489, 1497, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_44 :
    m5b_18aba_evBoxOk 4 ⟨1497, 1505, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_45 :
    m5b_18aba_evBoxOk 4 ⟨1505, 1513, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_46 :
    m5b_18aba_evBoxOk 4 ⟨1513, 1521, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_47 :
    m5b_18aba_evBoxOk 4 ⟨1521, 1529, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_48 :
    m5b_18aba_evBoxOk 4 ⟨1529, 1537, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_49 :
    m5b_18aba_evBoxOk 4 ⟨1537, 1545, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_50 :
    m5b_18aba_evBoxOk 4 ⟨1545, 1553, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_51 :
    m5b_18aba_evBoxOk 4 ⟨1553, 1561, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_52 :
    m5b_18aba_evBoxOk 4 ⟨1561, 1569, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_53 :
    m5b_18aba_evBoxOk 4 ⟨1569, 1577, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_54 :
    m5b_18aba_evBoxOk 4 ⟨1577, 1585, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_55 :
    m5b_18aba_evBoxOk 4 ⟨1585, 1593, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_56 :
    m5b_18aba_evBoxOk 4 ⟨1593, 1601, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_57 :
    m5b_18aba_evBoxOk 4 ⟨1601, 1609, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_58 :
    m5b_18aba_evBoxOk 4 ⟨1609, 1617, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_59 :
    m5b_18aba_evBoxOk 4 ⟨1617, 1625, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_60 :
    m5b_18aba_evBoxOk 4 ⟨1625, 1633, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_61 :
    m5b_18aba_evBoxOk 4 ⟨1633, 1641, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_62 :
    m5b_18aba_evBoxOk 4 ⟨1641, 1649, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_63 :
    m5b_18aba_evBoxOk 4 ⟨1649, 1657, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_64 :
    m5b_18aba_evBoxOk 4 ⟨1657, 1665, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_65 :
    m5b_18aba_evBoxOk 4 ⟨1665, 1673, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_66 :
    m5b_18aba_evBoxOk 4 ⟨1673, 1681, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_67 :
    m5b_18aba_evBoxOk 4 ⟨1681, 1689, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_68 :
    m5b_18aba_evBoxOk 4 ⟨1689, 1697, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_69 :
    m5b_18aba_evBoxOk 4 ⟨1697, 1705, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_70 :
    m5b_18aba_evBoxOk 4 ⟨1705, 1713, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_71 :
    m5b_18aba_evBoxOk 4 ⟨1713, 1721, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_72 :
    m5b_18aba_evBoxOk 4 ⟨1721, 1729, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_73 :
    m5b_18aba_evBoxOk 4 ⟨1729, 1737, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_74 :
    m5b_18aba_evBoxOk 4 ⟨1737, 1745, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_75 :
    m5b_18aba_evBoxOk 4 ⟨1745, 1753, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_76 :
    m5b_18aba_evBoxOk 4 ⟨1753, 1761, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_77 :
    m5b_18aba_evBoxOk 4 ⟨1761, 1769, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_78 :
    m5b_18aba_evBoxOk 4 ⟨1769, 1777, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_79 :
    m5b_18aba_evBoxOk 4 ⟨1777, 1785, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_80 :
    m5b_18aba_evBoxOk 4 ⟨1785, 1793, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_81 :
    m5b_18aba_evBoxOk 4 ⟨1793, 1801, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_82 :
    m5b_18aba_evBoxOk 4 ⟨1801, 1809, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_83 :
    m5b_18aba_evBoxOk 4 ⟨1809, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_84 :
    m5b_18aba_evBoxOk 4 ⟨1817, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_85 :
    m5b_18aba_evBoxOk 4 ⟨1825, 1833, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_86 :
    m5b_18aba_evBoxOk 4 ⟨1833, 1841, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_87 :
    m5b_18aba_evBoxOk 4 ⟨1841, 1849, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_88 :
    m5b_18aba_evBoxOk 4 ⟨1849, 1857, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_89 :
    m5b_18aba_evBoxOk 4 ⟨1857, 1865, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_90 :
    m5b_18aba_evBoxOk 4 ⟨1865, 1873, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_91 :
    m5b_18aba_evBoxOk 4 ⟨1873, 1881, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_92 :
    m5b_18aba_evBoxOk 4 ⟨1881, 1889, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_93 :
    m5b_18aba_evBoxOk 4 ⟨1889, 1897, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_94 :
    m5b_18aba_evBoxOk 4 ⟨1897, 1905, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_95 :
    m5b_18aba_evBoxOk 4 ⟨1905, 1913, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_96 :
    m5b_18aba_evBoxOk 4 ⟨1913, 1921, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_97 :
    m5b_18aba_evBoxOk 4 ⟨1921, 1929, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_98 :
    m5b_18aba_evBoxOk 4 ⟨1929, 1937, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_99 :
    m5b_18aba_evBoxOk 4 ⟨1937, 1945, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_100 :
    m5b_18aba_evBoxOk 4 ⟨1945, 1953, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_101 :
    m5b_18aba_evBoxOk 4 ⟨1953, 1961, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_102 :
    m5b_18aba_evBoxOk 4 ⟨1961, 1969, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_103 :
    m5b_18aba_evBoxOk 4 ⟨1969, 1977, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_104 :
    m5b_18aba_evBoxOk 4 ⟨1977, 1985, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_105 :
    m5b_18aba_evBoxOk 4 ⟨1985, 1993, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_106 :
    m5b_18aba_evBoxOk 4 ⟨1993, 2001, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_107 :
    m5b_18aba_evBoxOk 4 ⟨2001, 2009, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_108 :
    m5b_18aba_evBoxOk 4 ⟨2009, 2017, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_109 :
    m5b_18aba_evBoxOk 4 ⟨2017, 2025, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_110 :
    m5b_18aba_evBoxOk 4 ⟨2025, 2033, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_111 :
    m5b_18aba_evBoxOk 4 ⟨2033, 2041, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_112 :
    m5b_18aba_evBoxOk 4 ⟨2041, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_113 :
    m5b_18aba_evBoxOk 4 ⟨2049, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_114 :
    m5b_18aba_evBoxOk 4 ⟨2057, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_115 :
    m5b_18aba_evBoxOk 4 ⟨2065, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_116 :
    m5b_18aba_evBoxOk 4 ⟨2073, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_117 :
    m5b_18aba_evBoxOk 4 ⟨2081, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_118 :
    m5b_18aba_evBoxOk 4 ⟨2089, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_119 :
    m5b_18aba_evBoxOk 4 ⟨2097, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_120 :
    m5b_18aba_evBoxOk 4 ⟨2105, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_121 :
    m5b_18aba_evBoxOk 4 ⟨2113, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_122 :
    m5b_18aba_evBoxOk 4 ⟨2121, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_123 :
    m5b_18aba_evBoxOk 4 ⟨2129, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_124 :
    m5b_18aba_evBoxOk 4 ⟨2137, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_125 :
    m5b_18aba_evBoxOk 4 ⟨2145, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_126 :
    m5b_18aba_evBoxOk 4 ⟨2153, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_127 :
    m5b_18aba_evBoxOk 4 ⟨2161, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_128 :
    m5b_18aba_evBoxOk 4 ⟨2169, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_129 :
    m5b_18aba_evBoxOk 4 ⟨2177, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_130 :
    m5b_18aba_evBoxOk 4 ⟨2185, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_131 :
    m5b_18aba_evBoxOk 4 ⟨2193, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_132 :
    m5b_18aba_evBoxOk 4 ⟨2201, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_133 :
    m5b_18aba_evBoxOk 4 ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_134 :
    m5b_18aba_evBoxOk 4 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_135 :
    m5b_18aba_evBoxOk 4 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_136 :
    m5b_18aba_evBoxOk 4 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_137 :
    m5b_18aba_evBoxOk 4 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_138 :
    m5b_18aba_evBoxOk 4 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_139 :
    m5b_18aba_evBoxOk 4 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_140 :
    m5b_18aba_evBoxOk 4 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_141 :
    m5b_18aba_evBoxOk 4 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_142 :
    m5b_18aba_evBoxOk 4 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_143 :
    m5b_18aba_evBoxOk 4 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_144 :
    m5b_18aba_evBoxOk 4 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_145 :
    m5b_18aba_evBoxOk 4 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_146 :
    m5b_18aba_evBoxOk 4 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_147 :
    m5b_18aba_evBoxOk 4 ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_148 :
    m5b_18aba_evBoxOk 4 ⟨2329, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_149 :
    m5b_18aba_evBoxOk 4 ⟨2337, 2345, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_150 :
    m5b_18aba_evBoxOk 4 ⟨2345, 2361, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_151 :
    m5b_18aba_evBoxOk 4 ⟨2361, 2377, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_152 :
    m5b_18aba_evBoxOk 4 ⟨2377, 2393, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_153 :
    m5b_18aba_evBoxOk 4 ⟨2393, 2409, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_154 :
    m5b_18aba_evBoxOk 4 ⟨2409, 2425, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_155 :
    m5b_18aba_evBoxOk 4 ⟨2425, 2441, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_156 :
    m5b_18aba_evBoxOk 4 ⟨2441, 2457, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_157 :
    m5b_18aba_evBoxOk 4 ⟨2457, 2473, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_158 :
    m5b_18aba_evBoxOk 4 ⟨2473, 2489, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_159 :
    m5b_18aba_evBoxOk 4 ⟨2489, 2505, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_160 :
    m5b_18aba_evBoxOk 4 ⟨2505, 2521, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_161 :
    m5b_18aba_evBoxOk 4 ⟨2521, 2537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_162 :
    m5b_18aba_evBoxOk 4 ⟨2537, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_163 :
    m5b_18aba_evBoxOk 4 ⟨2553, 2569, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_164 :
    m5b_18aba_evBoxOk 4 ⟨2569, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_165 :
    m5b_18aba_evBoxOk 4 ⟨2585, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_166 :
    m5b_18aba_evBoxOk 4 ⟨2601, 2617, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_167 :
    m5b_18aba_evBoxOk 4 ⟨2617, 2633, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_168 :
    m5b_18aba_evBoxOk 4 ⟨2633, 2649, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_169 :
    m5b_18aba_evBoxOk 4 ⟨2649, 2665, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_170 :
    m5b_18aba_evBoxOk 4 ⟨2665, 2681, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_171 :
    m5b_18aba_evBoxOk 4 ⟨2681, 2697, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_172 :
    m5b_18aba_evBoxOk 4 ⟨2697, 2713, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_173 :
    m5b_18aba_evBoxOk 4 ⟨2713, 2729, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_174 :
    m5b_18aba_evBoxOk 4 ⟨2729, 2745, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_175 :
    m5b_18aba_evBoxOk 4 ⟨2745, 2761, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_176 :
    m5b_18aba_evBoxOk 4 ⟨2761, 2777, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_177 :
    m5b_18aba_evBoxOk 4 ⟨2777, 2793, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_178 :
    m5b_18aba_evBoxOk 4 ⟨2793, 2809, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_179 :
    m5b_18aba_evBoxOk 4 ⟨2809, 2825, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_180 :
    m5b_18aba_evBoxOk 4 ⟨2825, 2841, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_181 :
    m5b_18aba_evBoxOk 4 ⟨2841, 2873, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_182 :
    m5b_18aba_evBoxOk 4 ⟨2873, 2905, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_183 :
    m5b_18aba_evBoxOk 4 ⟨2905, 2937, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_184 :
    m5b_18aba_evBoxOk 4 ⟨2937, 2969, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_185 :
    m5b_18aba_evBoxOk 4 ⟨2969, 3001, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_186 :
    m5b_18aba_evBoxOk 4 ⟨3001, 3033, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_187 :
    m5b_18aba_evBoxOk 4 ⟨3033, 3065, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_188 :
    m5b_18aba_evBoxOk 4 ⟨3065, 3097, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_189 :
    m5b_18aba_evBoxOk 4 ⟨3097, 3129, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_190 :
    m5b_18aba_evBoxOk 4 ⟨3129, 3161, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_191 :
    m5b_18aba_evBoxOk 4 ⟨3161, 3193, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_192 :
    m5b_18aba_evBoxOk 4 ⟨3193, 3225, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_193 :
    m5b_18aba_evBoxOk 4 ⟨3225, 3257, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_194 :
    m5b_18aba_evBoxOk 4 ⟨3257, 3289, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_195 :
    m5b_18aba_evBoxOk 4 ⟨3289, 3321, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_196 :
    m5b_18aba_evBoxOk 4 ⟨3321, 3353, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_197 :
    m5b_18aba_evBoxOk 4 ⟨3353, 3385, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_198 :
    m5b_18aba_evBoxOk 4 ⟨3385, 3417, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_199 :
    m5b_18aba_evBoxOk 4 ⟨3417, 3481, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_200 :
    m5b_18aba_evBoxOk 4 ⟨3481, 3545, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_201 :
    m5b_18aba_evBoxOk 4 ⟨3545, 3609, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_202 :
    m5b_18aba_evBoxOk 4 ⟨3609, 3673, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_203 :
    m5b_18aba_evBoxOk 4 ⟨3673, 3737, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_204 :
    m5b_18aba_evBoxOk 4 ⟨3737, 3801, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_205 :
    m5b_18aba_evBoxOk 4 ⟨3801, 3865, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_206 :
    m5b_18aba_evBoxOk 4 ⟨3865, 3929, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_207 :
    m5b_18aba_evBoxOk 4 ⟨3929, 3993, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_208 :
    m5b_18aba_evBoxOk 4 ⟨3993, 4057, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_209 :
    m5b_18aba_evBoxOk 4 ⟨4057, 4121, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_210 :
    m5b_18aba_evBoxOk 4 ⟨4121, 4185, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_211 :
    m5b_18aba_evBoxOk 4 ⟨4185, 4249, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_212 :
    m5b_18aba_evBoxOk 4 ⟨4249, 4313, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_213 :
    m5b_18aba_evBoxOk 4 ⟨4313, 4377, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_214 :
    m5b_18aba_evBoxOk 4 ⟨4377, 4441, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_215 :
    m5b_18aba_evBoxOk 4 ⟨4441, 4505, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_216 :
    m5b_18aba_evBoxOk 4 ⟨4505, 4633, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_217 :
    m5b_18aba_evBoxOk 4 ⟨4633, 4761, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_218 :
    m5b_18aba_evBoxOk 4 ⟨4761, 4889, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_219 :
    m5b_18aba_evBoxOk 4 ⟨4889, 5017, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_220 :
    m5b_18aba_evBoxOk 4 ⟨5017, 5145, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_221 :
    m5b_18aba_evBoxOk 4 ⟨5145, 5273, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_222 :
    m5b_18aba_evBoxOk 4 ⟨5273, 5401, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_223 :
    m5b_18aba_evBoxOk 4 ⟨5401, 5529, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_224 :
    m5b_18aba_evBoxOk 4 ⟨5529, 5657, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_225 :
    m5b_18aba_evBoxOk 4 ⟨5657, 5785, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_226 :
    m5b_18aba_evBoxOk 4 ⟨5785, 5913, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_227 :
    m5b_18aba_evBoxOk 4 ⟨5913, 6041, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_228 :
    m5b_18aba_evBoxOk 4 ⟨6041, 6169, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_229 :
    m5b_18aba_evBoxOk 4 ⟨6169, 6297, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_230 :
    m5b_18aba_evBoxOk 4 ⟨6297, 6425, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_231 :
    m5b_18aba_evBoxOk 4 ⟨6425, 6553, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_232 :
    m5b_18aba_evBoxOk 4 ⟨6553, 6681, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_233 :
    m5b_18aba_evBoxOk 4 ⟨6681, 6809, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_234 :
    m5b_18aba_evBoxOk 4 ⟨6809, 7065, 256, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_235 :
    m5b_18aba_evBoxOk 4 ⟨7065, 7321, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_236 :
    m5b_18aba_evBoxOk 4 ⟨7321, 7577, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_237 :
    m5b_18aba_evBoxOk 4 ⟨7577, 7833, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_238 :
    m5b_18aba_evBoxOk 4 ⟨7833, 8089, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_239 :
    m5b_18aba_evBoxOk 4 ⟨8089, 8345, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_240 :
    m5b_18aba_evBoxOk 4 ⟨8345, 8601, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_241 :
    m5b_18aba_evBoxOk 4 ⟨8601, 8857, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_242 :
    m5b_18aba_evBoxOk 4 ⟨8857, 9113, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_243 :
    m5b_18aba_evBoxOk 4 ⟨9113, 9369, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_244 :
    m5b_18aba_evBoxOk 4 ⟨9369, 9625, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_245 :
    m5b_18aba_evBoxOk 4 ⟨9625, 9881, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_246 :
    m5b_18aba_evBoxOk 4 ⟨9881, 10137, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_247 :
    m5b_18aba_evBoxOk 4 ⟨10137, 10393, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_248 :
    m5b_18aba_evBoxOk 4 ⟨10393, 10649, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_249 :
    m5b_18aba_evBoxOk 4 ⟨10649, 10905, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_250 :
    m5b_18aba_evBoxOk 4 ⟨10905, 11161, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_251 :
    m5b_18aba_evBoxOk 4 ⟨11161, 11417, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_252 :
    m5b_18aba_evBoxOk 4 ⟨11417, 11673, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_253 :
    m5b_18aba_evBoxOk 4 ⟨11673, 12185, 256, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_254 :
    m5b_18aba_evBoxOk 4 ⟨12185, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_18aba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_m11 m5b_18aba_m12 m5b_18aba_m22
      m5b_18aba_m11Col m5b_18aba_m12Col m5b_18aba_m22Col
      m5b_18aba_hsI m5b_18aba_hσI m5b_18aba_heI
      4 48 1
      1625 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_m11 m5b_18aba_m12 m5b_18aba_m22
      m5b_18aba_m11Col m5b_18aba_m12Col m5b_18aba_m22Col
      m5b_18aba_hsI m5b_18aba_hσI m5b_18aba_heI
      4 48 1
      5 1 (m5b_18aba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_59 <|
  hr
private theorem m5b_18aba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_m11 m5b_18aba_m12 m5b_18aba_m22
      m5b_18aba_m11Col m5b_18aba_m12Col m5b_18aba_m22Col
      m5b_18aba_hsI m5b_18aba_hσI m5b_18aba_heI
      4 48 1
      2105 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_m11 m5b_18aba_m12 m5b_18aba_m22
      m5b_18aba_m11Col m5b_18aba_m12Col m5b_18aba_m22Col
      m5b_18aba_hsI m5b_18aba_hσI m5b_18aba_heI
      4 48 1
      1625 256 (m5b_18aba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_119 <|
  hr
private theorem m5b_18aba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_m11 m5b_18aba_m12 m5b_18aba_m22
      m5b_18aba_m11Col m5b_18aba_m12Col m5b_18aba_m22Col
      m5b_18aba_hsI m5b_18aba_hσI m5b_18aba_heI
      4 48 1
      2825 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_m11 m5b_18aba_m12 m5b_18aba_m22
      m5b_18aba_m11Col m5b_18aba_m12Col m5b_18aba_m22Col
      m5b_18aba_hsI m5b_18aba_hσI m5b_18aba_heI
      4 48 1
      2105 256 (m5b_18aba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_179 <|
  hr
private theorem m5b_18aba_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_m11 m5b_18aba_m12 m5b_18aba_m22
      m5b_18aba_m11Col m5b_18aba_m12Col m5b_18aba_m22Col
      m5b_18aba_hsI m5b_18aba_hσI m5b_18aba_heI
      4 48 1
      8345 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_m11 m5b_18aba_m12 m5b_18aba_m22
      m5b_18aba_m11Col m5b_18aba_m12Col m5b_18aba_m22Col
      m5b_18aba_hsI m5b_18aba_hσI m5b_18aba_heI
      4 48 1
      2825 256 (m5b_18aba_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_239 <|
  hr
private theorem m5b_18aba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_m11 m5b_18aba_m12 m5b_18aba_m22
      m5b_18aba_m11Col m5b_18aba_m12Col m5b_18aba_m22Col
      m5b_18aba_hsI m5b_18aba_hσI m5b_18aba_heI
      4 48 1
      8345 256 m5b_18aba_ev4_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_ev4_254 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5b_18aba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_m11 m5b_18aba_m12 m5b_18aba_m22
      m5b_18aba_m11Col m5b_18aba_m12Col m5b_18aba_m22Col
      m5b_18aba_hsI m5b_18aba_hσI m5b_18aba_heI
      4 48 1
      5 1 m5b_18aba_ev4_boxes = true :=
  m5b_18aba_ev4_ok_s0 <|
  m5b_18aba_ev4_ok_s1 <|
  m5b_18aba_ev4_ok_s2 <|
  m5b_18aba_ev4_ok_s3 <|
  m5b_18aba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
