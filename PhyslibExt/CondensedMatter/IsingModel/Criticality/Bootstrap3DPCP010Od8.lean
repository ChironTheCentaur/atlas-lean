/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP010Core

/-!
# Parent Odd Continuum Chunk 8 for `[517/1000,5177/10000]x[5593/4000,1399/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp010_od8_s0_0 :
    pcp010_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_1 :
    pcp010_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_2 :
    pcp010_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_3 :
    pcp010_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_4 :
    pcp010_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_5 :
    pcp010_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_6 :
    pcp010_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_7 :
    pcp010_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_8 :
    pcp010_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_9 :
    pcp010_odBoxOk 8
      ⟨156, 157, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_10 :
    pcp010_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_11 :
    pcp010_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_12 :
    pcp010_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_13 :
    pcp010_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_14 :
    pcp010_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_15 :
    pcp010_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_16 :
    pcp010_odBoxOk 8
      ⟨320, 321, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_17 :
    pcp010_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_18 :
    pcp010_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_19 :
    pcp010_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_20 :
    pcp010_odBoxOk 8
      ⟨645, 646, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_21 :
    pcp010_odBoxOk 8
      ⟨1292, 1293, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_22 :
    pcp010_odBoxOk 8
      ⟨1293, 1294, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_23 :
    pcp010_odBoxOk 8
      ⟨1294, 1295, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_24 :
    pcp010_odBoxOk 8
      ⟨1295, 1296, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_25 :
    pcp010_odBoxOk 8
      ⟨1296, 1297, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_26 :
    pcp010_odBoxOk 8
      ⟨1297, 1298, 128, 38, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_27 :
    pcp010_odBoxOk 8
      ⟨1298, 1299, 128, 38, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_28 :
    pcp010_odBoxOk 8
      ⟨1299, 1300, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_29 :
    pcp010_odBoxOk 8
      ⟨1300, 1301, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_30 :
    pcp010_odBoxOk 8
      ⟨1301, 1302, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_31 :
    pcp010_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_32 :
    pcp010_odBoxOk 8
      ⟨1303, 1305, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_33 :
    pcp010_odBoxOk 8
      ⟨1305, 1307, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_34 :
    pcp010_odBoxOk 8
      ⟨1307, 1309, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_35 :
    pcp010_odBoxOk 8
      ⟨1309, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_36 :
    pcp010_odBoxOk 8
      ⟨1311, 1313, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_37 :
    pcp010_odBoxOk 8
      ⟨1313, 1317, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_38 :
    pcp010_odBoxOk 8
      ⟨1317, 1321, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_39 :
    pcp010_odBoxOk 8
      ⟨1321, 1325, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_40 :
    pcp010_odBoxOk 8
      ⟨1325, 1329, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_41 :
    pcp010_odBoxOk 8
      ⟨1329, 1333, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_42 :
    pcp010_odBoxOk 8
      ⟨1333, 1337, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_43 :
    pcp010_odBoxOk 8
      ⟨1337, 1341, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_44 :
    pcp010_odBoxOk 8
      ⟨1341, 1345, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_45 :
    pcp010_odBoxOk 8
      ⟨1345, 1353, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_46 :
    pcp010_odBoxOk 8
      ⟨1353, 1361, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_47 :
    pcp010_odBoxOk 8
      ⟨1361, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_48 :
    pcp010_odBoxOk 8
      ⟨1369, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_49 :
    pcp010_odBoxOk 8
      ⟨1377, 1385, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_50 :
    pcp010_odBoxOk 8
      ⟨1385, 1393, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_51 :
    pcp010_odBoxOk 8
      ⟨1393, 1401, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_52 :
    pcp010_odBoxOk 8
      ⟨1401, 1409, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_53 :
    pcp010_odBoxOk 8
      ⟨1409, 1417, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_54 :
    pcp010_odBoxOk 8
      ⟨1417, 1425, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_55 :
    pcp010_odBoxOk 8
      ⟨1425, 1433, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_56 :
    pcp010_odBoxOk 8
      ⟨1433, 1441, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_57 :
    pcp010_odBoxOk 8
      ⟨1441, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_58 :
    pcp010_odBoxOk 8
      ⟨1449, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_59 :
    pcp010_odBoxOk 8
      ⟨1457, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_60 :
    pcp010_odBoxOk 8
      ⟨1465, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_61 :
    pcp010_odBoxOk 8
      ⟨1473, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_62 :
    pcp010_odBoxOk 8
      ⟨1481, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_63 :
    pcp010_odBoxOk 8
      ⟨1489, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_64 :
    pcp010_odBoxOk 8
      ⟨1497, 1505, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_65 :
    pcp010_odBoxOk 8
      ⟨1505, 1521, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_66 :
    pcp010_odBoxOk 8
      ⟨1521, 1537, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_67 :
    pcp010_odBoxOk 8
      ⟨1537, 1553, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_68 :
    pcp010_odBoxOk 8
      ⟨1553, 1569, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_69 :
    pcp010_odBoxOk 8
      ⟨1569, 1585, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_70 :
    pcp010_odBoxOk 8
      ⟨1585, 1601, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_71 :
    pcp010_odBoxOk 8
      ⟨1601, 1617, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_72 :
    pcp010_odBoxOk 8
      ⟨1617, 1633, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_73 :
    pcp010_odBoxOk 8
      ⟨1633, 1649, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_74 :
    pcp010_odBoxOk 8
      ⟨1649, 1665, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_75 :
    pcp010_odBoxOk 8
      ⟨1665, 1681, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_76 :
    pcp010_odBoxOk 8
      ⟨1681, 1697, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_77 :
    pcp010_odBoxOk 8
      ⟨1697, 1713, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_78 :
    pcp010_odBoxOk 8
      ⟨1713, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_79 :
    pcp010_odBoxOk 8
      ⟨1729, 1745, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_80 :
    pcp010_odBoxOk 8
      ⟨1745, 1761, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_81 :
    pcp010_odBoxOk 8
      ⟨1761, 1777, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_82 :
    pcp010_odBoxOk 8
      ⟨1777, 1793, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_83 :
    pcp010_odBoxOk 8
      ⟨1793, 1809, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_84 :
    pcp010_odBoxOk 8
      ⟨1809, 1825, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_85 :
    pcp010_odBoxOk 8
      ⟨1825, 1841, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_86 :
    pcp010_odBoxOk 8
      ⟨1841, 1857, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_87 :
    pcp010_odBoxOk 8
      ⟨1857, 1873, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_88 :
    pcp010_odBoxOk 8
      ⟨1873, 1889, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_89 :
    pcp010_odBoxOk 8
      ⟨1889, 1921, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_90 :
    pcp010_odBoxOk 8
      ⟨1921, 1953, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_91 :
    pcp010_odBoxOk 8
      ⟨1953, 1985, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_92 :
    pcp010_odBoxOk 8
      ⟨1985, 2017, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_93 :
    pcp010_odBoxOk 8
      ⟨2017, 2049, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_94 :
    pcp010_odBoxOk 8
      ⟨2049, 2081, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_95 :
    pcp010_odBoxOk 8
      ⟨2081, 2113, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_96 :
    pcp010_odBoxOk 8
      ⟨2113, 2145, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_97 :
    pcp010_odBoxOk 8
      ⟨2145, 2177, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_98 :
    pcp010_odBoxOk 8
      ⟨2177, 2209, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_99 :
    pcp010_odBoxOk 8
      ⟨2209, 2241, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_100 :
    pcp010_odBoxOk 8
      ⟨2241, 2273, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_101 :
    pcp010_odBoxOk 8
      ⟨2273, 2305, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_102 :
    pcp010_odBoxOk 8
      ⟨2305, 2337, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_103 :
    pcp010_odBoxOk 8
      ⟨2337, 2401, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_104 :
    pcp010_odBoxOk 8
      ⟨2401, 2465, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_105 :
    pcp010_odBoxOk 8
      ⟨2465, 2529, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_106 :
    pcp010_odBoxOk 8
      ⟨2529, 2593, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_107 :
    pcp010_odBoxOk 8
      ⟨2593, 2657, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_108 :
    pcp010_odBoxOk 8
      ⟨2657, 2721, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_109 :
    pcp010_odBoxOk 8
      ⟨2721, 2785, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_110 :
    pcp010_odBoxOk 8
      ⟨2785, 2849, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_111 :
    pcp010_odBoxOk 8
      ⟨2849, 2913, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_112 :
    pcp010_odBoxOk 8
      ⟨2913, 2977, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_113 :
    pcp010_odBoxOk 8
      ⟨2977, 3041, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_114 :
    pcp010_odBoxOk 8
      ⟨3041, 3105, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_115 :
    pcp010_odBoxOk 8
      ⟨3105, 3169, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_116 :
    pcp010_odBoxOk 8
      ⟨3169, 3233, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_117 :
    pcp010_odBoxOk 8
      ⟨3233, 3361, 128, 23, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_118 :
    pcp010_odBoxOk 8
      ⟨3361, 3489, 128, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_119 :
    pcp010_odBoxOk 8
      ⟨3489, 3617, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_120 :
    pcp010_odBoxOk 8
      ⟨3617, 3745, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_121 :
    pcp010_odBoxOk 8
      ⟨3745, 3873, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_122 :
    pcp010_odBoxOk 8
      ⟨3873, 4001, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_123 :
    pcp010_odBoxOk 8
      ⟨4001, 4129, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_124 :
    pcp010_odBoxOk 8
      ⟨4129, 4257, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_125 :
    pcp010_odBoxOk 8
      ⟨4257, 4385, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_126 :
    pcp010_odBoxOk 8
      ⟨4385, 4513, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_127 :
    pcp010_odBoxOk 8
      ⟨4513, 4641, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_128 :
    pcp010_odBoxOk 8
      ⟨4641, 4769, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_129 :
    pcp010_odBoxOk 8
      ⟨4769, 4897, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_130 :
    pcp010_odBoxOk 8
      ⟨4897, 5025, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_131 :
    pcp010_odBoxOk 8
      ⟨5025, 5153, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_132 :
    pcp010_odBoxOk 8
      ⟨5153, 5281, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_133 :
    pcp010_odBoxOk 8
      ⟨5281, 5409, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_134 :
    pcp010_odBoxOk 8
      ⟨5409, 5665, 128, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_135 :
    pcp010_odBoxOk 8
      ⟨11330, 11809, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od8_s0_136 :
    pcp010_odBoxOk 8
      ⟨11809, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp010_od8_s0_boxes_c0 : List OddFastBox :=
  [⟨72, 73, 8, 39, 10, 1, true⟩, ⟨73, 74, 8, 39, 9, 1, true⟩, ⟨74, 75, 8, 39, 10, 1, true⟩,
   ⟨150, 151, 16, 39, 8, 1, true⟩, ⟨151, 152, 16, 39, 8, 1, true⟩,
   ⟨152, 153, 16, 39, 9, 1, false⟩, ⟨153, 154, 16, 39, 9, 1, false⟩,
   ⟨154, 155, 16, 39, 9, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 11, 1, false⟩, ⟨314, 315, 32, 39, 9, 1, false⟩,
   ⟨315, 316, 32, 39, 9, 1, false⟩, ⟨316, 317, 32, 39, 9, 1, false⟩,
   ⟨317, 318, 32, 39, 9, 1, false⟩, ⟨318, 319, 32, 39, 10, 1, false⟩,
   ⟨319, 320, 32, 39, 11, 1, false⟩, ⟨320, 321, 32, 38, 13, 1, false⟩,
   ⟨642, 643, 64, 38, 10, 1, false⟩, ⟨643, 644, 64, 38, 11, 1, false⟩,
   ⟨644, 645, 64, 38, 11, 1, false⟩, ⟨645, 646, 64, 38, 12, 1, false⟩,
   ⟨1292, 1293, 128, 38, 11, 1, false⟩, ⟨1293, 1294, 128, 38, 11, 1, false⟩,
   ⟨1294, 1295, 128, 38, 12, 1, false⟩, ⟨1295, 1296, 128, 38, 13, 1, false⟩,
   ⟨1296, 1297, 128, 38, 13, 1, false⟩, ⟨1297, 1298, 128, 38, 15, 1, false⟩,
   ⟨1298, 1299, 128, 38, 15, 1, false⟩, ⟨1299, 1300, 128, 38, 14, 1, false⟩,
   ⟨1300, 1301, 128, 38, 13, 1, false⟩, ⟨1301, 1302, 128, 38, 12, 1, false⟩,
   ⟨1302, 1303, 128, 38, 11, 1, false⟩, ⟨1303, 1305, 128, 38, 14, 1, false⟩,
   ⟨1305, 1307, 128, 38, 12, 1, false⟩, ⟨1307, 1309, 128, 38, 11, 1, false⟩,
   ⟨1309, 1311, 128, 38, 11, 1, false⟩, ⟨1311, 1313, 128, 38, 10, 1, false⟩,
   ⟨1313, 1317, 128, 38, 13, 1, false⟩, ⟨1317, 1321, 128, 38, 11, 1, false⟩,
   ⟨1321, 1325, 128, 38, 10, 1, false⟩, ⟨1325, 1329, 128, 38, 9, 1, false⟩,
   ⟨1329, 1333, 128, 38, 9, 1, false⟩, ⟨1333, 1337, 128, 38, 9, 1, false⟩,
   ⟨1337, 1341, 128, 38, 9, 1, false⟩, ⟨1341, 1345, 128, 38, 9, 1, false⟩,
   ⟨1345, 1353, 128, 38, 11, 1, false⟩, ⟨1353, 1361, 128, 38, 10, 1, false⟩,
   ⟨1361, 1369, 128, 38, 9, 1, false⟩, ⟨1369, 1377, 128, 38, 9, 1, false⟩,
   ⟨1377, 1385, 128, 38, 8, 1, false⟩, ⟨1385, 1393, 128, 38, 8, 1, false⟩,
   ⟨1393, 1401, 128, 38, 8, 1, false⟩, ⟨1401, 1409, 128, 38, 8, 1, false⟩,
   ⟨1409, 1417, 128, 37, 8, 1, false⟩, ⟨1417, 1425, 128, 37, 8, 1, false⟩,
   ⟨1425, 1433, 128, 37, 7, 1, false⟩, ⟨1433, 1441, 128, 37, 7, 1, false⟩,
   ⟨1441, 1449, 128, 37, 7, 1, false⟩, ⟨1449, 1457, 128, 37, 7, 1, false⟩,
   ⟨1457, 1465, 128, 37, 7, 1, false⟩]
def pcp010_od8_s0_boxes_c1 : List OddFastBox :=
  [⟨1465, 1473, 128, 37, 7, 1, false⟩, ⟨1473, 1481, 128, 37, 7, 1, false⟩,
   ⟨1481, 1489, 128, 37, 7, 1, false⟩, ⟨1489, 1497, 128, 37, 7, 1, false⟩,
   ⟨1497, 1505, 128, 37, 7, 1, false⟩, ⟨1505, 1521, 128, 37, 11, 1, false⟩,
   ⟨1521, 1537, 128, 37, 9, 1, false⟩, ⟨1537, 1553, 128, 36, 9, 1, false⟩,
   ⟨1553, 1569, 128, 36, 9, 1, false⟩, ⟨1569, 1585, 128, 36, 8, 1, false⟩,
   ⟨1585, 1601, 128, 36, 8, 1, false⟩, ⟨1601, 1617, 128, 36, 8, 1, false⟩,
   ⟨1617, 1633, 128, 36, 8, 1, false⟩, ⟨1633, 1649, 128, 36, 8, 1, false⟩,
   ⟨1649, 1665, 128, 36, 7, 1, false⟩, ⟨1665, 1681, 128, 35, 7, 1, false⟩,
   ⟨1681, 1697, 128, 35, 7, 1, false⟩, ⟨1697, 1713, 128, 35, 7, 1, false⟩,
   ⟨1713, 1729, 128, 35, 7, 1, false⟩, ⟨1729, 1745, 128, 35, 7, 1, false⟩,
   ⟨1745, 1761, 128, 35, 7, 1, false⟩, ⟨1761, 1777, 128, 35, 7, 1, false⟩,
   ⟨1777, 1793, 128, 35, 6, 1, false⟩, ⟨1793, 1809, 128, 34, 6, 1, false⟩,
   ⟨1809, 1825, 128, 34, 6, 1, false⟩, ⟨1825, 1841, 128, 34, 6, 1, false⟩,
   ⟨1841, 1857, 128, 34, 6, 1, false⟩, ⟨1857, 1873, 128, 34, 6, 1, false⟩,
   ⟨1873, 1889, 128, 34, 6, 1, false⟩, ⟨1889, 1921, 128, 34, 9, 1, false⟩,
   ⟨1921, 1953, 128, 33, 7, 1, false⟩, ⟨1953, 1985, 128, 33, 7, 1, false⟩,
   ⟨1985, 2017, 128, 33, 7, 1, false⟩, ⟨2017, 2049, 128, 33, 6, 1, false⟩,
   ⟨2049, 2081, 128, 32, 6, 1, false⟩, ⟨2081, 2113, 128, 32, 6, 1, false⟩,
   ⟨2113, 2145, 128, 32, 6, 1, false⟩, ⟨2145, 2177, 128, 32, 5, 1, false⟩,
   ⟨2177, 2209, 128, 31, 7, 0, false⟩, ⟨2209, 2241, 128, 31, 6, 0, false⟩,
   ⟨2241, 2273, 128, 31, 6, 0, false⟩, ⟨2273, 2305, 128, 31, 5, 0, false⟩,
   ⟨2305, 2337, 128, 30, 5, 0, false⟩, ⟨2337, 2401, 128, 30, 7, 1, false⟩,
   ⟨2401, 2465, 128, 30, 6, 1, false⟩, ⟨2465, 2529, 128, 29, 7, 0, false⟩,
   ⟨2529, 2593, 128, 29, 6, 0, false⟩, ⟨2593, 2657, 128, 28, 6, 0, false⟩,
   ⟨2657, 2721, 128, 28, 5, 0, false⟩, ⟨2721, 2785, 128, 27, 5, 0, false⟩,
   ⟨2785, 2849, 128, 27, 5, 0, false⟩, ⟨2849, 2913, 128, 26, 5, 0, false⟩,
   ⟨2913, 2977, 128, 26, 5, 0, false⟩, ⟨2977, 3041, 128, 25, 5, 0, false⟩,
   ⟨3041, 3105, 128, 25, 5, 0, false⟩, ⟨3105, 3169, 128, 24, 5, 0, false⟩,
   ⟨3169, 3233, 128, 24, 5, 0, false⟩, ⟨3233, 3361, 128, 23, 9, 1, false⟩,
   ⟨3361, 3489, 128, 22, 7, 0, false⟩, ⟨3489, 3617, 128, 21, 6, 0, false⟩]
def pcp010_od8_s0_boxes_c2 : List OddFastBox :=
  [⟨3617, 3745, 128, 20, 5, 0, false⟩, ⟨3745, 3873, 128, 19, 5, 0, false⟩,
   ⟨3873, 4001, 128, 18, 5, 0, false⟩, ⟨4001, 4129, 128, 17, 5, 0, false⟩,
   ⟨4129, 4257, 128, 16, 5, 0, false⟩, ⟨4257, 4385, 128, 15, 5, 0, false⟩,
   ⟨4385, 4513, 128, 14, 5, 0, false⟩, ⟨4513, 4641, 128, 13, 5, 0, false⟩,
   ⟨4641, 4769, 128, 12, 5, 0, false⟩, ⟨4769, 4897, 128, 11, 5, 0, false⟩,
   ⟨4897, 5025, 128, 10, 4, 0, false⟩, ⟨5025, 5153, 128, 9, 4, 0, false⟩,
   ⟨5153, 5281, 128, 8, 4, 0, false⟩, ⟨5281, 5409, 128, 7, 4, 0, false⟩,
   ⟨5409, 5665, 128, 6, 6, 0, false⟩, ⟨11330, 11809, 256, 4, 4, 0, false⟩,
   ⟨11809, 12288, 256, 2, 2, 0, false⟩]
def pcp010_od8_s0_boxes : List OddFastBox :=
  pcp010_od8_s0_boxes_c0 ++ pcp010_od8_s0_boxes_c1 ++ pcp010_od8_s0_boxes_c2
private theorem pcp010_od8_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 8 48 1 12288 256
      1465 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 8 48 1 12288 256
      72 8 (pcp010_od8_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_59 <|
  hr
private theorem pcp010_od8_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 8 48 1 12288 256
      3617 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 8 48 1 12288 256
      1465 128 (pcp010_od8_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_119 <|
  hr
private theorem pcp010_od8_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 8 48 1 12288 256
      3617 128 pcp010_od8_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od8_s0_136 <|
  checkOddSegFast_nil (by decide)
theorem pcp010_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 8 48 1 12288 256
      72 8 pcp010_od8_s0_boxes = true :=
  pcp010_od8_s0_ok_s0 <|
  pcp010_od8_s0_ok_s1 <|
  pcp010_od8_s0_ok_last

theorem pcp010_od8_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 8
        72 8 12288 256) :=
  pcp010_oddSeg 8 72 8 (by decide) 12288 256 (by decide)
    pcp010_od8_s0_boxes rfl pcp010_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
