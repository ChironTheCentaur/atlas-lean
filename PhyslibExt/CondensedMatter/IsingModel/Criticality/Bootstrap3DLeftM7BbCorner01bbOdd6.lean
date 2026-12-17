/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner01bbCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.515]x[1.359375,1.36125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bbco_01bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_01bb_od6_0 :
    m7bbco_01bb_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_1 :
    m7bbco_01bb_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_2 :
    m7bbco_01bb_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_3 :
    m7bbco_01bb_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_4 :
    m7bbco_01bb_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_5 :
    m7bbco_01bb_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_6 :
    m7bbco_01bb_odBoxOk 6
      ⟨119, 120, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_7 :
    m7bbco_01bb_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_8 :
    m7bbco_01bb_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_9 :
    m7bbco_01bb_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_10 :
    m7bbco_01bb_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_11 :
    m7bbco_01bb_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_12 :
    m7bbco_01bb_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_13 :
    m7bbco_01bb_odBoxOk 6
      ⟨488, 489, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_14 :
    m7bbco_01bb_odBoxOk 6
      ⟨978, 979, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_15 :
    m7bbco_01bb_odBoxOk 6
      ⟨979, 980, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_16 :
    m7bbco_01bb_odBoxOk 6
      ⟨980, 981, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_17 :
    m7bbco_01bb_odBoxOk 6
      ⟨981, 982, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_18 :
    m7bbco_01bb_odBoxOk 6
      ⟨982, 983, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_19 :
    m7bbco_01bb_odBoxOk 6
      ⟨983, 984, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_20 :
    m7bbco_01bb_odBoxOk 6
      ⟨984, 985, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_21 :
    m7bbco_01bb_odBoxOk 6
      ⟨985, 987, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_22 :
    m7bbco_01bb_odBoxOk 6
      ⟨987, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_23 :
    m7bbco_01bb_odBoxOk 6
      ⟨989, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_24 :
    m7bbco_01bb_odBoxOk 6
      ⟨991, 995, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_25 :
    m7bbco_01bb_odBoxOk 6
      ⟨995, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_26 :
    m7bbco_01bb_odBoxOk 6
      ⟨999, 1003, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_27 :
    m7bbco_01bb_odBoxOk 6
      ⟨1003, 1007, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_28 :
    m7bbco_01bb_odBoxOk 6
      ⟨1007, 1011, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_29 :
    m7bbco_01bb_odBoxOk 6
      ⟨1011, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_30 :
    m7bbco_01bb_odBoxOk 6
      ⟨1019, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_31 :
    m7bbco_01bb_odBoxOk 6
      ⟨1027, 1035, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_32 :
    m7bbco_01bb_odBoxOk 6
      ⟨1035, 1043, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_33 :
    m7bbco_01bb_odBoxOk 6
      ⟨1043, 1051, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_34 :
    m7bbco_01bb_odBoxOk 6
      ⟨1051, 1059, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_35 :
    m7bbco_01bb_odBoxOk 6
      ⟨1059, 1067, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_36 :
    m7bbco_01bb_odBoxOk 6
      ⟨1067, 1083, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_37 :
    m7bbco_01bb_odBoxOk 6
      ⟨1083, 1099, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_38 :
    m7bbco_01bb_odBoxOk 6
      ⟨1099, 1115, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_39 :
    m7bbco_01bb_odBoxOk 6
      ⟨1115, 1131, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_40 :
    m7bbco_01bb_odBoxOk 6
      ⟨1131, 1147, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_41 :
    m7bbco_01bb_odBoxOk 6
      ⟨1147, 1163, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_42 :
    m7bbco_01bb_odBoxOk 6
      ⟨1163, 1179, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_43 :
    m7bbco_01bb_odBoxOk 6
      ⟨1179, 1195, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_44 :
    m7bbco_01bb_odBoxOk 6
      ⟨1195, 1211, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_45 :
    m7bbco_01bb_odBoxOk 6
      ⟨1211, 1227, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_46 :
    m7bbco_01bb_odBoxOk 6
      ⟨1227, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_47 :
    m7bbco_01bb_odBoxOk 6
      ⟨1243, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_48 :
    m7bbco_01bb_odBoxOk 6
      ⟨1259, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_49 :
    m7bbco_01bb_odBoxOk 6
      ⟨1275, 1291, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_50 :
    m7bbco_01bb_odBoxOk 6
      ⟨1291, 1307, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_51 :
    m7bbco_01bb_odBoxOk 6
      ⟨1307, 1323, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_52 :
    m7bbco_01bb_odBoxOk 6
      ⟨1323, 1339, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_53 :
    m7bbco_01bb_odBoxOk 6
      ⟨1339, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_54 :
    m7bbco_01bb_odBoxOk 6
      ⟨1355, 1371, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_55 :
    m7bbco_01bb_odBoxOk 6
      ⟨1371, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_56 :
    m7bbco_01bb_odBoxOk 6
      ⟨1387, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_57 :
    m7bbco_01bb_odBoxOk 6
      ⟨1403, 1419, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_58 :
    m7bbco_01bb_odBoxOk 6
      ⟨1419, 1435, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_59 :
    m7bbco_01bb_odBoxOk 6
      ⟨1435, 1451, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_60 :
    m7bbco_01bb_odBoxOk 6
      ⟨1451, 1467, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_61 :
    m7bbco_01bb_odBoxOk 6
      ⟨1467, 1483, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_62 :
    m7bbco_01bb_odBoxOk 6
      ⟨1483, 1491, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_63 :
    m7bbco_01bb_odBoxOk 6
      ⟨1491, 1499, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_64 :
    m7bbco_01bb_odBoxOk 6
      ⟨1499, 1507, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_65 :
    m7bbco_01bb_odBoxOk 6
      ⟨1507, 1515, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_66 :
    m7bbco_01bb_odBoxOk 6
      ⟨1515, 1523, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_67 :
    m7bbco_01bb_odBoxOk 6
      ⟨1523, 1531, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_68 :
    m7bbco_01bb_odBoxOk 6
      ⟨1531, 1539, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_69 :
    m7bbco_01bb_odBoxOk 6
      ⟨1539, 1547, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_70 :
    m7bbco_01bb_odBoxOk 6
      ⟨1547, 1555, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_71 :
    m7bbco_01bb_odBoxOk 6
      ⟨1555, 1563, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_72 :
    m7bbco_01bb_odBoxOk 6
      ⟨1563, 1571, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_73 :
    m7bbco_01bb_odBoxOk 6
      ⟨1571, 1587, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_74 :
    m7bbco_01bb_odBoxOk 6
      ⟨1587, 1603, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_75 :
    m7bbco_01bb_odBoxOk 6
      ⟨1603, 1619, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_76 :
    m7bbco_01bb_odBoxOk 6
      ⟨1619, 1635, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_77 :
    m7bbco_01bb_odBoxOk 6
      ⟨1635, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_78 :
    m7bbco_01bb_odBoxOk 6
      ⟨1651, 1667, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_79 :
    m7bbco_01bb_odBoxOk 6
      ⟨1667, 1683, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_80 :
    m7bbco_01bb_odBoxOk 6
      ⟨1683, 1699, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_81 :
    m7bbco_01bb_odBoxOk 6
      ⟨1699, 1715, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_82 :
    m7bbco_01bb_odBoxOk 6
      ⟨1715, 1731, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_83 :
    m7bbco_01bb_odBoxOk 6
      ⟨1731, 1763, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_84 :
    m7bbco_01bb_odBoxOk 6
      ⟨1763, 1795, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_85 :
    m7bbco_01bb_odBoxOk 6
      ⟨1795, 1827, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_86 :
    m7bbco_01bb_odBoxOk 6
      ⟨1827, 1859, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_87 :
    m7bbco_01bb_odBoxOk 6
      ⟨1859, 1891, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_88 :
    m7bbco_01bb_odBoxOk 6
      ⟨1891, 1923, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_89 :
    m7bbco_01bb_odBoxOk 6
      ⟨1923, 1955, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_90 :
    m7bbco_01bb_odBoxOk 6
      ⟨1955, 1987, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_91 :
    m7bbco_01bb_odBoxOk 6
      ⟨1987, 2019, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_92 :
    m7bbco_01bb_odBoxOk 6
      ⟨2019, 2083, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_93 :
    m7bbco_01bb_odBoxOk 6
      ⟨2083, 2147, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_94 :
    m7bbco_01bb_odBoxOk 6
      ⟨2147, 2211, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_95 :
    m7bbco_01bb_odBoxOk 6
      ⟨2211, 2275, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_96 :
    m7bbco_01bb_odBoxOk 6
      ⟨2275, 2339, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_97 :
    m7bbco_01bb_odBoxOk 6
      ⟨2339, 2403, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_98 :
    m7bbco_01bb_odBoxOk 6
      ⟨2403, 2467, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_99 :
    m7bbco_01bb_odBoxOk 6
      ⟨2467, 2531, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_100 :
    m7bbco_01bb_odBoxOk 6
      ⟨2531, 2595, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_101 :
    m7bbco_01bb_odBoxOk 6
      ⟨2595, 2723, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_102 :
    m7bbco_01bb_odBoxOk 6
      ⟨2723, 2851, 128, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_103 :
    m7bbco_01bb_odBoxOk 6
      ⟨2851, 2979, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_104 :
    m7bbco_01bb_odBoxOk 6
      ⟨2979, 3107, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_105 :
    m7bbco_01bb_odBoxOk 6
      ⟨3107, 3235, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_106 :
    m7bbco_01bb_odBoxOk 6
      ⟨3235, 3363, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_107 :
    m7bbco_01bb_odBoxOk 6
      ⟨3363, 3491, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_108 :
    m7bbco_01bb_odBoxOk 6
      ⟨3491, 3619, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_109 :
    m7bbco_01bb_odBoxOk 6
      ⟨3619, 3747, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_110 :
    m7bbco_01bb_odBoxOk 6
      ⟨3747, 4003, 128, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_111 :
    m7bbco_01bb_odBoxOk 6
      ⟨4003, 4259, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_112 :
    m7bbco_01bb_odBoxOk 6
      ⟨4259, 4515, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_113 :
    m7bbco_01bb_odBoxOk 6
      ⟨4515, 4771, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_114 :
    m7bbco_01bb_odBoxOk 6
      ⟨4771, 5027, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_115 :
    m7bbco_01bb_odBoxOk 6
      ⟨5027, 5283, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_116 :
    m7bbco_01bb_odBoxOk 6
      ⟨5283, 5539, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_117 :
    m7bbco_01bb_odBoxOk 6
      ⟨5539, 5795, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_118 :
    m7bbco_01bb_odBoxOk 6
      ⟨5795, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 6
      48 1
      1451 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 6
      48 1
      7 1 (m7bbco_01bb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_59 <|
  hr
private theorem m7bbco_01bb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 6
      48 1
      1451 128 m7bbco_01bb_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od6_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_01bb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 6
      48 1
      7 1 m7bbco_01bb_od6_boxes = true :=
  m7bbco_01bb_od6_ok_s0 <|
  m7bbco_01bb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
