/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.515]x[1.355625,1.356562]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bbco_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00bba_od6_0 :
    m7bbco_00bba_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_1 :
    m7bbco_00bba_odBoxOk 6
      ⟨57, 58, 8, 41, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_2 :
    m7bbco_00bba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_3 :
    m7bbco_00bba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_4 :
    m7bbco_00bba_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_5 :
    m7bbco_00bba_odBoxOk 6
      ⟨119, 120, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_6 :
    m7bbco_00bba_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_7 :
    m7bbco_00bba_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_8 :
    m7bbco_00bba_odBoxOk 6
      ⟨242, 243, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_9 :
    m7bbco_00bba_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_10 :
    m7bbco_00bba_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_11 :
    m7bbco_00bba_odBoxOk 6
      ⟨488, 489, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_12 :
    m7bbco_00bba_odBoxOk 6
      ⟨978, 979, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_13 :
    m7bbco_00bba_odBoxOk 6
      ⟨979, 980, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_14 :
    m7bbco_00bba_odBoxOk 6
      ⟨980, 981, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_15 :
    m7bbco_00bba_odBoxOk 6
      ⟨981, 982, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_16 :
    m7bbco_00bba_odBoxOk 6
      ⟨982, 983, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_17 :
    m7bbco_00bba_odBoxOk 6
      ⟨983, 984, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_18 :
    m7bbco_00bba_odBoxOk 6
      ⟨984, 985, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_19 :
    m7bbco_00bba_odBoxOk 6
      ⟨985, 987, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_20 :
    m7bbco_00bba_odBoxOk 6
      ⟨987, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_21 :
    m7bbco_00bba_odBoxOk 6
      ⟨989, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_22 :
    m7bbco_00bba_odBoxOk 6
      ⟨991, 993, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_23 :
    m7bbco_00bba_odBoxOk 6
      ⟨993, 997, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_24 :
    m7bbco_00bba_odBoxOk 6
      ⟨997, 1001, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_25 :
    m7bbco_00bba_odBoxOk 6
      ⟨1001, 1005, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_26 :
    m7bbco_00bba_odBoxOk 6
      ⟨1005, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_27 :
    m7bbco_00bba_odBoxOk 6
      ⟨1009, 1017, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_28 :
    m7bbco_00bba_odBoxOk 6
      ⟨1017, 1025, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_29 :
    m7bbco_00bba_odBoxOk 6
      ⟨1025, 1033, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_30 :
    m7bbco_00bba_odBoxOk 6
      ⟨1033, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_31 :
    m7bbco_00bba_odBoxOk 6
      ⟨1041, 1049, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_32 :
    m7bbco_00bba_odBoxOk 6
      ⟨1049, 1057, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_33 :
    m7bbco_00bba_odBoxOk 6
      ⟨1057, 1065, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_34 :
    m7bbco_00bba_odBoxOk 6
      ⟨1065, 1081, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_35 :
    m7bbco_00bba_odBoxOk 6
      ⟨1081, 1097, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_36 :
    m7bbco_00bba_odBoxOk 6
      ⟨1097, 1113, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_37 :
    m7bbco_00bba_odBoxOk 6
      ⟨1113, 1129, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_38 :
    m7bbco_00bba_odBoxOk 6
      ⟨1129, 1145, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_39 :
    m7bbco_00bba_odBoxOk 6
      ⟨1145, 1161, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_40 :
    m7bbco_00bba_odBoxOk 6
      ⟨1161, 1177, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_41 :
    m7bbco_00bba_odBoxOk 6
      ⟨1177, 1193, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_42 :
    m7bbco_00bba_odBoxOk 6
      ⟨1193, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_43 :
    m7bbco_00bba_odBoxOk 6
      ⟨1209, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_44 :
    m7bbco_00bba_odBoxOk 6
      ⟨1225, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_45 :
    m7bbco_00bba_odBoxOk 6
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_46 :
    m7bbco_00bba_odBoxOk 6
      ⟨1257, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_47 :
    m7bbco_00bba_odBoxOk 6
      ⟨1273, 1289, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_48 :
    m7bbco_00bba_odBoxOk 6
      ⟨1289, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_49 :
    m7bbco_00bba_odBoxOk 6
      ⟨1305, 1321, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_50 :
    m7bbco_00bba_odBoxOk 6
      ⟨1321, 1337, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_51 :
    m7bbco_00bba_odBoxOk 6
      ⟨1337, 1353, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_52 :
    m7bbco_00bba_odBoxOk 6
      ⟨1353, 1369, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_53 :
    m7bbco_00bba_odBoxOk 6
      ⟨1369, 1385, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_54 :
    m7bbco_00bba_odBoxOk 6
      ⟨1385, 1401, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_55 :
    m7bbco_00bba_odBoxOk 6
      ⟨1401, 1417, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_56 :
    m7bbco_00bba_odBoxOk 6
      ⟨1417, 1433, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_57 :
    m7bbco_00bba_odBoxOk 6
      ⟨1433, 1449, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_58 :
    m7bbco_00bba_odBoxOk 6
      ⟨1449, 1465, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_59 :
    m7bbco_00bba_odBoxOk 6
      ⟨1465, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_60 :
    m7bbco_00bba_odBoxOk 6
      ⟨1473, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_61 :
    m7bbco_00bba_odBoxOk 6
      ⟨1481, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_62 :
    m7bbco_00bba_odBoxOk 6
      ⟨1489, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_63 :
    m7bbco_00bba_odBoxOk 6
      ⟨1497, 1505, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_64 :
    m7bbco_00bba_odBoxOk 6
      ⟨1505, 1513, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_65 :
    m7bbco_00bba_odBoxOk 6
      ⟨1513, 1521, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_66 :
    m7bbco_00bba_odBoxOk 6
      ⟨1521, 1529, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_67 :
    m7bbco_00bba_odBoxOk 6
      ⟨1529, 1537, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_68 :
    m7bbco_00bba_odBoxOk 6
      ⟨1537, 1545, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_69 :
    m7bbco_00bba_odBoxOk 6
      ⟨1545, 1553, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_70 :
    m7bbco_00bba_odBoxOk 6
      ⟨1553, 1561, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_71 :
    m7bbco_00bba_odBoxOk 6
      ⟨1561, 1569, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_72 :
    m7bbco_00bba_odBoxOk 6
      ⟨1569, 1577, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_73 :
    m7bbco_00bba_odBoxOk 6
      ⟨1577, 1593, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_74 :
    m7bbco_00bba_odBoxOk 6
      ⟨1593, 1609, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_75 :
    m7bbco_00bba_odBoxOk 6
      ⟨1609, 1625, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_76 :
    m7bbco_00bba_odBoxOk 6
      ⟨1625, 1641, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_77 :
    m7bbco_00bba_odBoxOk 6
      ⟨1641, 1657, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_78 :
    m7bbco_00bba_odBoxOk 6
      ⟨1657, 1673, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_79 :
    m7bbco_00bba_odBoxOk 6
      ⟨1673, 1689, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_80 :
    m7bbco_00bba_odBoxOk 6
      ⟨1689, 1705, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_81 :
    m7bbco_00bba_odBoxOk 6
      ⟨1705, 1721, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_82 :
    m7bbco_00bba_odBoxOk 6
      ⟨1721, 1753, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_83 :
    m7bbco_00bba_odBoxOk 6
      ⟨1753, 1785, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_84 :
    m7bbco_00bba_odBoxOk 6
      ⟨1785, 1817, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_85 :
    m7bbco_00bba_odBoxOk 6
      ⟨1817, 1849, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_86 :
    m7bbco_00bba_odBoxOk 6
      ⟨1849, 1881, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_87 :
    m7bbco_00bba_odBoxOk 6
      ⟨1881, 1913, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_88 :
    m7bbco_00bba_odBoxOk 6
      ⟨1913, 1945, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_89 :
    m7bbco_00bba_odBoxOk 6
      ⟨1945, 1977, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_90 :
    m7bbco_00bba_odBoxOk 6
      ⟨1977, 2009, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_91 :
    m7bbco_00bba_odBoxOk 6
      ⟨2009, 2073, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_92 :
    m7bbco_00bba_odBoxOk 6
      ⟨2073, 2137, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_93 :
    m7bbco_00bba_odBoxOk 6
      ⟨2137, 2201, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_94 :
    m7bbco_00bba_odBoxOk 6
      ⟨2201, 2265, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_95 :
    m7bbco_00bba_odBoxOk 6
      ⟨2265, 2329, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_96 :
    m7bbco_00bba_odBoxOk 6
      ⟨2329, 2393, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_97 :
    m7bbco_00bba_odBoxOk 6
      ⟨2393, 2457, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_98 :
    m7bbco_00bba_odBoxOk 6
      ⟨2457, 2521, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_99 :
    m7bbco_00bba_odBoxOk 6
      ⟨2521, 2585, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_100 :
    m7bbco_00bba_odBoxOk 6
      ⟨2585, 2713, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_101 :
    m7bbco_00bba_odBoxOk 6
      ⟨2713, 2841, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_102 :
    m7bbco_00bba_odBoxOk 6
      ⟨2841, 2969, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_103 :
    m7bbco_00bba_odBoxOk 6
      ⟨2969, 3097, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_104 :
    m7bbco_00bba_odBoxOk 6
      ⟨3097, 3225, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_105 :
    m7bbco_00bba_odBoxOk 6
      ⟨3225, 3353, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_106 :
    m7bbco_00bba_odBoxOk 6
      ⟨3353, 3481, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_107 :
    m7bbco_00bba_odBoxOk 6
      ⟨3481, 3609, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_108 :
    m7bbco_00bba_odBoxOk 6
      ⟨3609, 3737, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_109 :
    m7bbco_00bba_odBoxOk 6
      ⟨3737, 3993, 128, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_110 :
    m7bbco_00bba_odBoxOk 6
      ⟨3993, 4249, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_111 :
    m7bbco_00bba_odBoxOk 6
      ⟨4249, 4505, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_112 :
    m7bbco_00bba_odBoxOk 6
      ⟨4505, 4761, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_113 :
    m7bbco_00bba_odBoxOk 6
      ⟨4761, 5017, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_114 :
    m7bbco_00bba_odBoxOk 6
      ⟨5017, 5273, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_115 :
    m7bbco_00bba_odBoxOk 6
      ⟨5273, 5529, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_116 :
    m7bbco_00bba_odBoxOk 6
      ⟨5529, 5785, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_117 :
    m7bbco_00bba_odBoxOk 6
      ⟨5785, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 6
      48 1
      1473 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 6
      48 1
      7 1 (m7bbco_00bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_59 <|
  hr
private theorem m7bbco_00bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 6
      48 1
      1473 128 m7bbco_00bba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od6_117 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 6
      48 1
      7 1 m7bbco_00bba_od6_boxes = true :=
  m7bbco_00bba_od6_ok_s0 <|
  m7bbco_00bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
