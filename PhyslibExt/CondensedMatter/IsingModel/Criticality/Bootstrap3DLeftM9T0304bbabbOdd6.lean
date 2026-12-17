/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbabbCore

/-!
# Mixed Odd Chunk 6 for `[0.516875,0.517]x[1.388125,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t03_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04bbabb_od6_0 :
    m9t03_04bbabb_odBoxOk 6
      ⟨56, 57, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_1 :
    m9t03_04bbabb_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_2 :
    m9t03_04bbabb_odBoxOk 6
      ⟨58, 59, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_3 :
    m9t03_04bbabb_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_4 :
    m9t03_04bbabb_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_5 :
    m9t03_04bbabb_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_6 :
    m9t03_04bbabb_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_7 :
    m9t03_04bbabb_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_8 :
    m9t03_04bbabb_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_9 :
    m9t03_04bbabb_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_10 :
    m9t03_04bbabb_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_11 :
    m9t03_04bbabb_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_12 :
    m9t03_04bbabb_odBoxOk 6
      ⟨248, 249, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_13 :
    m9t03_04bbabb_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_14 :
    m9t03_04bbabb_odBoxOk 6
      ⟨499, 500, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_15 :
    m9t03_04bbabb_odBoxOk 6
      ⟨500, 501, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_16 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1002, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_17 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1003, 1004, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_18 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1004, 1005, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_19 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1005, 1006, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_20 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1006, 1007, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_21 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1007, 1008, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_22 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1008, 1009, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_23 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1009, 1011, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_24 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1011, 1013, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_25 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1013, 1015, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_26 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1015, 1019, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_27 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1019, 1023, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_28 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1023, 1027, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_29 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1027, 1031, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_30 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1031, 1035, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_31 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1035, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_32 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1043, 1051, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_33 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1051, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_34 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1059, 1067, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_35 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1067, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_36 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1075, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_37 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1083, 1091, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_38 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1091, 1107, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_39 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1107, 1123, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_40 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1123, 1139, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_41 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1139, 1155, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_42 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1155, 1171, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_43 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1171, 1187, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_44 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1187, 1203, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_45 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1203, 1219, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_46 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1219, 1235, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_47 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1235, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_48 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1251, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_49 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1267, 1283, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_50 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1283, 1299, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_51 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1299, 1315, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_52 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1315, 1331, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_53 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1331, 1347, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_54 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1347, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_55 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1363, 1379, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_56 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1379, 1395, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_57 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1395, 1411, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_58 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1411, 1427, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_59 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1427, 1443, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_60 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1443, 1451, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_61 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1451, 1459, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_62 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1459, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_63 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1467, 1475, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_64 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1475, 1483, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_65 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1483, 1491, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_66 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1491, 1499, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_67 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1499, 1507, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_68 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1507, 1515, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_69 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1515, 1523, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_70 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1523, 1531, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_71 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1531, 1539, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_72 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1539, 1547, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_73 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1547, 1555, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_74 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1555, 1563, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_75 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1563, 1571, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_76 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1571, 1579, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_77 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1579, 1587, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_78 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1587, 1595, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_79 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1595, 1603, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_80 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1603, 1611, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_81 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1611, 1619, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_82 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1619, 1627, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_83 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1627, 1635, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_84 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1635, 1651, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_85 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1651, 1667, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_86 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1667, 1683, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_87 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1683, 1699, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_88 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1699, 1715, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_89 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1715, 1731, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_90 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1731, 1747, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_91 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1747, 1763, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_92 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1763, 1779, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_93 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1779, 1811, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_94 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1811, 1843, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_95 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1843, 1875, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_96 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1875, 1907, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_97 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1907, 1939, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_98 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1939, 1971, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_99 :
    m9t03_04bbabb_odBoxOk 6
      ⟨1971, 2003, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_100 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2003, 2035, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_101 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2035, 2067, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_102 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2067, 2099, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_103 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2099, 2131, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_104 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2131, 2195, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_105 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2195, 2259, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_106 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2259, 2323, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_107 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2323, 2387, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_108 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2387, 2451, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_109 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2451, 2515, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_110 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2515, 2579, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_111 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2579, 2643, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_112 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2643, 2707, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_113 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2707, 2771, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_114 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2771, 2835, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_115 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2835, 2899, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_116 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2899, 2963, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_117 :
    m9t03_04bbabb_odBoxOk 6
      ⟨2963, 3091, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_118 :
    m9t03_04bbabb_odBoxOk 6
      ⟨3091, 3219, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_119 :
    m9t03_04bbabb_odBoxOk 6
      ⟨3219, 3347, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_120 :
    m9t03_04bbabb_odBoxOk 6
      ⟨3347, 3475, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_121 :
    m9t03_04bbabb_odBoxOk 6
      ⟨3475, 3603, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_122 :
    m9t03_04bbabb_odBoxOk 6
      ⟨3603, 3731, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_123 :
    m9t03_04bbabb_odBoxOk 6
      ⟨3731, 3859, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_124 :
    m9t03_04bbabb_odBoxOk 6
      ⟨3859, 3987, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_125 :
    m9t03_04bbabb_odBoxOk 6
      ⟨3987, 4115, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_126 :
    m9t03_04bbabb_odBoxOk 6
      ⟨4115, 4243, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_127 :
    m9t03_04bbabb_odBoxOk 6
      ⟨4243, 4371, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_128 :
    m9t03_04bbabb_odBoxOk 6
      ⟨4371, 4499, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_129 :
    m9t03_04bbabb_odBoxOk 6
      ⟨4499, 4627, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_130 :
    m9t03_04bbabb_odBoxOk 6
      ⟨4627, 4755, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_131 :
    m9t03_04bbabb_odBoxOk 6
      ⟨4755, 4883, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_132 :
    m9t03_04bbabb_odBoxOk 6
      ⟨4883, 5139, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_133 :
    m9t03_04bbabb_odBoxOk 6
      ⟨5139, 5395, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_134 :
    m9t03_04bbabb_odBoxOk 6
      ⟨5395, 5651, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_135 :
    m9t03_04bbabb_odBoxOk 6
      ⟨11302, 11795, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_136 :
    m9t03_04bbabb_odBoxOk 6
      ⟨11795, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 6
      48 1
      1443 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 6
      48 1
      7 1 (m9t03_04bbabb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_59 <|
  hr
private theorem m9t03_04bbabb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 6
      48 1
      3347 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 6
      48 1
      1443 128 (m9t03_04bbabb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_119 <|
  hr
private theorem m9t03_04bbabb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 6
      48 1
      3347 128 m9t03_04bbabb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od6_136 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t03_04bbabb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 6
      48 1
      7 1 m9t03_04bbabb_od6_boxes = true :=
  m9t03_04bbabb_od6_ok_s0 <|
  m9t03_04bbabb_od6_ok_s1 <|
  m9t03_04bbabb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
