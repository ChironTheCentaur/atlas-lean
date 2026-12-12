/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbabbCore

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.396625,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t07p_02bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbabb_od8_0 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨72, 73, 8, 39, 12, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_1 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_2 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_3 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_4 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_5 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_6 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_7 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_8 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_9 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨157, 158, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_10 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_11 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_12 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_13 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_14 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_15 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_16 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_17 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_18 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨645, 646, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_19 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1292, 1293, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_20 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1293, 1294, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_21 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1294, 1295, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_22 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1295, 1296, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_23 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1296, 1297, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_24 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1297, 1298, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_25 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1298, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_26 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1299, 1301, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_27 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1301, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_28 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1303, 1305, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_29 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1305, 1307, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_30 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1307, 1311, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_31 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1311, 1315, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_32 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1315, 1319, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_33 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1319, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_34 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1323, 1327, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_35 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1327, 1331, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_36 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1331, 1339, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_37 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1339, 1347, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_38 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1347, 1355, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_39 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1355, 1363, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_40 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1363, 1371, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_41 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1371, 1379, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_42 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1379, 1387, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_43 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1387, 1395, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_44 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1395, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_45 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1403, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_46 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1411, 1419, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_47 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1419, 1427, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_48 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1427, 1443, 128, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_49 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1443, 1459, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_50 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1459, 1475, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_51 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1475, 1491, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_52 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1491, 1507, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_53 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1507, 1523, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_54 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1523, 1539, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_55 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1539, 1555, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_56 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1555, 1571, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_57 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1571, 1587, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_58 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1587, 1603, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_59 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1603, 1619, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_60 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1619, 1635, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_61 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1635, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_62 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1651, 1667, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_63 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1667, 1683, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_64 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1683, 1699, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_65 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1699, 1715, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_66 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1715, 1731, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_67 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1731, 1747, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_68 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1747, 1763, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_69 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1763, 1779, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_70 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1779, 1795, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_71 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1795, 1827, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_72 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1827, 1859, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_73 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1859, 1891, 128, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_74 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1891, 1923, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_75 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1923, 1955, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_76 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1955, 1987, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_77 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨1987, 2019, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_78 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2019, 2051, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_79 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2051, 2083, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_80 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2083, 2115, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_81 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2115, 2147, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_82 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2147, 2179, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_83 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2179, 2243, 128, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_84 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2243, 2307, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_85 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2307, 2371, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_86 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2371, 2435, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_87 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2435, 2499, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_88 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2499, 2563, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_89 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2563, 2627, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_90 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2627, 2691, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_91 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2691, 2755, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_92 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2755, 2819, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_93 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2819, 2883, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_94 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2883, 2947, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_95 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨2947, 3075, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_96 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨3075, 3203, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_97 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨3203, 3331, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_98 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨3331, 3459, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_99 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨3459, 3587, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_100 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨3587, 3715, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_101 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨3715, 3843, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_102 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨3843, 3971, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_103 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨3971, 4099, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_104 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨4099, 4227, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_105 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨4227, 4355, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_106 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨4355, 4483, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_107 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨4483, 4611, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_108 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨4611, 4739, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_109 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨4739, 4995, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_110 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨4995, 5251, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_111 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨5251, 5507, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_112 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨5507, 5763, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_113 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨11526, 11907, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_114 :
    m9t07p_02bbabb_odBoxOk 8
      ⟨11907, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 8
      48 1
      1619 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 8
      48 1
      9 1 (m9t07p_02bbabb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_59 <|
  hr
private theorem m9t07p_02bbabb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 8
      48 1
      1619 128 m9t07p_02bbabb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od8_114 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_02bbabb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 8
      48 1
      9 1 m9t07p_02bbabb_od8_boxes = true :=
  m9t07p_02bbabb_od8_ok_s0 <|
  m9t07p_02bbabb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
