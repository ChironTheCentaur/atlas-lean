/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ06bCore

/-!
# Mixed Odd Chunk 8 for `[0.517525,0.5177]x[1.396,1.3962]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6rq_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_06b_od8_0 :
    b6rq_06b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_1 :
    b6rq_06b_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_2 :
    b6rq_06b_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_3 :
    b6rq_06b_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_4 :
    b6rq_06b_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_5 :
    b6rq_06b_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_6 :
    b6rq_06b_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_7 :
    b6rq_06b_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_8 :
    b6rq_06b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_9 :
    b6rq_06b_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_10 :
    b6rq_06b_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_11 :
    b6rq_06b_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_12 :
    b6rq_06b_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_13 :
    b6rq_06b_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_14 :
    b6rq_06b_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_15 :
    b6rq_06b_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_16 :
    b6rq_06b_odBoxOk 8
      ⟨644, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_17 :
    b6rq_06b_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_18 :
    b6rq_06b_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_19 :
    b6rq_06b_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_20 :
    b6rq_06b_odBoxOk 8
      ⟨648, 649, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_21 :
    b6rq_06b_odBoxOk 8
      ⟨1298, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_22 :
    b6rq_06b_odBoxOk 8
      ⟨1299, 1300, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_23 :
    b6rq_06b_odBoxOk 8
      ⟨1300, 1301, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_24 :
    b6rq_06b_odBoxOk 8
      ⟨1301, 1302, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_25 :
    b6rq_06b_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_26 :
    b6rq_06b_odBoxOk 8
      ⟨1303, 1304, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_27 :
    b6rq_06b_odBoxOk 8
      ⟨1304, 1305, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_28 :
    b6rq_06b_odBoxOk 8
      ⟨1305, 1307, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_29 :
    b6rq_06b_odBoxOk 8
      ⟨1307, 1309, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_30 :
    b6rq_06b_odBoxOk 8
      ⟨1309, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_31 :
    b6rq_06b_odBoxOk 8
      ⟨1311, 1313, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_32 :
    b6rq_06b_odBoxOk 8
      ⟨1313, 1315, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_33 :
    b6rq_06b_odBoxOk 8
      ⟨1315, 1319, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_34 :
    b6rq_06b_odBoxOk 8
      ⟨1319, 1323, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_35 :
    b6rq_06b_odBoxOk 8
      ⟨1323, 1327, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_36 :
    b6rq_06b_odBoxOk 8
      ⟨1327, 1331, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_37 :
    b6rq_06b_odBoxOk 8
      ⟨1331, 1335, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_38 :
    b6rq_06b_odBoxOk 8
      ⟨1335, 1339, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_39 :
    b6rq_06b_odBoxOk 8
      ⟨1339, 1347, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_40 :
    b6rq_06b_odBoxOk 8
      ⟨1347, 1355, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_41 :
    b6rq_06b_odBoxOk 8
      ⟨1355, 1363, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_42 :
    b6rq_06b_odBoxOk 8
      ⟨1363, 1371, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_43 :
    b6rq_06b_odBoxOk 8
      ⟨1371, 1379, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_44 :
    b6rq_06b_odBoxOk 8
      ⟨1379, 1387, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_45 :
    b6rq_06b_odBoxOk 8
      ⟨1387, 1395, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_46 :
    b6rq_06b_odBoxOk 8
      ⟨1395, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_47 :
    b6rq_06b_odBoxOk 8
      ⟨1403, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_48 :
    b6rq_06b_odBoxOk 8
      ⟨1411, 1419, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_49 :
    b6rq_06b_odBoxOk 8
      ⟨1419, 1427, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_50 :
    b6rq_06b_odBoxOk 8
      ⟨1427, 1435, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_51 :
    b6rq_06b_odBoxOk 8
      ⟨1435, 1443, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_52 :
    b6rq_06b_odBoxOk 8
      ⟨1443, 1459, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_53 :
    b6rq_06b_odBoxOk 8
      ⟨1459, 1475, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_54 :
    b6rq_06b_odBoxOk 8
      ⟨1475, 1491, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_55 :
    b6rq_06b_odBoxOk 8
      ⟨1491, 1507, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_56 :
    b6rq_06b_odBoxOk 8
      ⟨1507, 1523, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_57 :
    b6rq_06b_odBoxOk 8
      ⟨1523, 1539, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_58 :
    b6rq_06b_odBoxOk 8
      ⟨1539, 1555, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_59 :
    b6rq_06b_odBoxOk 8
      ⟨1555, 1571, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_60 :
    b6rq_06b_odBoxOk 8
      ⟨1571, 1587, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_61 :
    b6rq_06b_odBoxOk 8
      ⟨1587, 1603, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_62 :
    b6rq_06b_odBoxOk 8
      ⟨1603, 1619, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_63 :
    b6rq_06b_odBoxOk 8
      ⟨1619, 1635, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_64 :
    b6rq_06b_odBoxOk 8
      ⟨1635, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_65 :
    b6rq_06b_odBoxOk 8
      ⟨1651, 1667, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_66 :
    b6rq_06b_odBoxOk 8
      ⟨1667, 1683, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_67 :
    b6rq_06b_odBoxOk 8
      ⟨1683, 1699, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_68 :
    b6rq_06b_odBoxOk 8
      ⟨1699, 1715, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_69 :
    b6rq_06b_odBoxOk 8
      ⟨1715, 1731, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_70 :
    b6rq_06b_odBoxOk 8
      ⟨1731, 1747, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_71 :
    b6rq_06b_odBoxOk 8
      ⟨1747, 1763, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_72 :
    b6rq_06b_odBoxOk 8
      ⟨1763, 1779, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_73 :
    b6rq_06b_odBoxOk 8
      ⟨1779, 1795, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_74 :
    b6rq_06b_odBoxOk 8
      ⟨1795, 1827, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_75 :
    b6rq_06b_odBoxOk 8
      ⟨1827, 1859, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_76 :
    b6rq_06b_odBoxOk 8
      ⟨1859, 1891, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_77 :
    b6rq_06b_odBoxOk 8
      ⟨1891, 1923, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_78 :
    b6rq_06b_odBoxOk 8
      ⟨1923, 1955, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_79 :
    b6rq_06b_odBoxOk 8
      ⟨1955, 1987, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_80 :
    b6rq_06b_odBoxOk 8
      ⟨1987, 2019, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_81 :
    b6rq_06b_odBoxOk 8
      ⟨2019, 2051, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_82 :
    b6rq_06b_odBoxOk 8
      ⟨2051, 2083, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_83 :
    b6rq_06b_odBoxOk 8
      ⟨2083, 2115, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_84 :
    b6rq_06b_odBoxOk 8
      ⟨2115, 2147, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_85 :
    b6rq_06b_odBoxOk 8
      ⟨2147, 2179, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_86 :
    b6rq_06b_odBoxOk 8
      ⟨2179, 2211, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_87 :
    b6rq_06b_odBoxOk 8
      ⟨2211, 2275, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_88 :
    b6rq_06b_odBoxOk 8
      ⟨2275, 2339, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_89 :
    b6rq_06b_odBoxOk 8
      ⟨2339, 2403, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_90 :
    b6rq_06b_odBoxOk 8
      ⟨2403, 2467, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_91 :
    b6rq_06b_odBoxOk 8
      ⟨2467, 2531, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_92 :
    b6rq_06b_odBoxOk 8
      ⟨2531, 2595, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_93 :
    b6rq_06b_odBoxOk 8
      ⟨2595, 2659, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_94 :
    b6rq_06b_odBoxOk 8
      ⟨2659, 2723, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_95 :
    b6rq_06b_odBoxOk 8
      ⟨2723, 2787, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_96 :
    b6rq_06b_odBoxOk 8
      ⟨2787, 2851, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_97 :
    b6rq_06b_odBoxOk 8
      ⟨2851, 2915, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_98 :
    b6rq_06b_odBoxOk 8
      ⟨2915, 2979, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_99 :
    b6rq_06b_odBoxOk 8
      ⟨2979, 3043, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_100 :
    b6rq_06b_odBoxOk 8
      ⟨3043, 3171, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_101 :
    b6rq_06b_odBoxOk 8
      ⟨3171, 3299, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_102 :
    b6rq_06b_odBoxOk 8
      ⟨3299, 3427, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_103 :
    b6rq_06b_odBoxOk 8
      ⟨3427, 3555, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_104 :
    b6rq_06b_odBoxOk 8
      ⟨3555, 3683, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_105 :
    b6rq_06b_odBoxOk 8
      ⟨3683, 3811, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_106 :
    b6rq_06b_odBoxOk 8
      ⟨3811, 3939, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_107 :
    b6rq_06b_odBoxOk 8
      ⟨3939, 4067, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_108 :
    b6rq_06b_odBoxOk 8
      ⟨4067, 4195, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_109 :
    b6rq_06b_odBoxOk 8
      ⟨4195, 4323, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_110 :
    b6rq_06b_odBoxOk 8
      ⟨4323, 4451, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_111 :
    b6rq_06b_odBoxOk 8
      ⟨4451, 4579, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_112 :
    b6rq_06b_odBoxOk 8
      ⟨4579, 4707, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_113 :
    b6rq_06b_odBoxOk 8
      ⟨4707, 4835, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_114 :
    b6rq_06b_odBoxOk 8
      ⟨4835, 5091, 128, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_115 :
    b6rq_06b_odBoxOk 8
      ⟨5091, 5347, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_116 :
    b6rq_06b_odBoxOk 8
      ⟨5347, 5603, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_117 :
    b6rq_06b_odBoxOk 8
      ⟨5603, 5859, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_118 :
    b6rq_06b_odBoxOk 8
      ⟨5859, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 8
      48 1
      1571 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 8
      48 1
      9 1 (b6rq_06b_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_59 <|
  hr
private theorem b6rq_06b_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 8
      48 1
      1571 128 b6rq_06b_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od8_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_06b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 8
      48 1
      9 1 b6rq_06b_od8_boxes = true :=
  b6rq_06b_od8_ok_s0 <|
  b6rq_06b_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
