/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL02Core

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6sl_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_02_od6_0 :
    b6sl_02_odBoxOk 6
      ⟨112, 113, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_1 :
    b6sl_02_odBoxOk 6
      ⟨113, 114, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_2 :
    b6sl_02_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_3 :
    b6sl_02_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_4 :
    b6sl_02_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_5 :
    b6sl_02_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_6 :
    b6sl_02_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_7 :
    b6sl_02_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_8 :
    b6sl_02_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_9 :
    b6sl_02_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_10 :
    b6sl_02_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_11 :
    b6sl_02_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_12 :
    b6sl_02_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_13 :
    b6sl_02_odBoxOk 6
      ⟨245, 246, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_14 :
    b6sl_02_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_15 :
    b6sl_02_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_16 :
    b6sl_02_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_17 :
    b6sl_02_odBoxOk 6
      ⟨495, 496, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_18 :
    b6sl_02_odBoxOk 6
      ⟨992, 993, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_19 :
    b6sl_02_odBoxOk 6
      ⟨993, 994, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_20 :
    b6sl_02_odBoxOk 6
      ⟨994, 995, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_21 :
    b6sl_02_odBoxOk 6
      ⟨995, 996, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_22 :
    b6sl_02_odBoxOk 6
      ⟨996, 997, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_23 :
    b6sl_02_odBoxOk 6
      ⟨997, 998, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_24 :
    b6sl_02_odBoxOk 6
      ⟨998, 999, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_25 :
    b6sl_02_odBoxOk 6
      ⟨999, 1000, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_26 :
    b6sl_02_odBoxOk 6
      ⟨1000, 1001, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_27 :
    b6sl_02_odBoxOk 6
      ⟨1001, 1003, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_28 :
    b6sl_02_odBoxOk 6
      ⟨1003, 1005, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_29 :
    b6sl_02_odBoxOk 6
      ⟨1005, 1007, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_30 :
    b6sl_02_odBoxOk 6
      ⟨1007, 1009, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_31 :
    b6sl_02_odBoxOk 6
      ⟨1009, 1011, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_32 :
    b6sl_02_odBoxOk 6
      ⟨1011, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_33 :
    b6sl_02_odBoxOk 6
      ⟨1015, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_34 :
    b6sl_02_odBoxOk 6
      ⟨1019, 1023, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_35 :
    b6sl_02_odBoxOk 6
      ⟨1023, 1027, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_36 :
    b6sl_02_odBoxOk 6
      ⟨1027, 1031, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_37 :
    b6sl_02_odBoxOk 6
      ⟨1031, 1035, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_38 :
    b6sl_02_odBoxOk 6
      ⟨1035, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_39 :
    b6sl_02_odBoxOk 6
      ⟨1043, 1051, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_40 :
    b6sl_02_odBoxOk 6
      ⟨1051, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_41 :
    b6sl_02_odBoxOk 6
      ⟨1059, 1067, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_42 :
    b6sl_02_odBoxOk 6
      ⟨1067, 1075, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_43 :
    b6sl_02_odBoxOk 6
      ⟨1075, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_44 :
    b6sl_02_odBoxOk 6
      ⟨1083, 1091, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_45 :
    b6sl_02_odBoxOk 6
      ⟨1091, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_46 :
    b6sl_02_odBoxOk 6
      ⟨1099, 1107, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_47 :
    b6sl_02_odBoxOk 6
      ⟨1107, 1115, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_48 :
    b6sl_02_odBoxOk 6
      ⟨1115, 1123, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_49 :
    b6sl_02_odBoxOk 6
      ⟨1123, 1131, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_50 :
    b6sl_02_odBoxOk 6
      ⟨1131, 1147, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_51 :
    b6sl_02_odBoxOk 6
      ⟨1147, 1163, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_52 :
    b6sl_02_odBoxOk 6
      ⟨1163, 1179, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_53 :
    b6sl_02_odBoxOk 6
      ⟨1179, 1195, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_54 :
    b6sl_02_odBoxOk 6
      ⟨1195, 1211, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_55 :
    b6sl_02_odBoxOk 6
      ⟨1211, 1227, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_56 :
    b6sl_02_odBoxOk 6
      ⟨1227, 1243, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_57 :
    b6sl_02_odBoxOk 6
      ⟨1243, 1259, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_58 :
    b6sl_02_odBoxOk 6
      ⟨1259, 1275, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_59 :
    b6sl_02_odBoxOk 6
      ⟨1275, 1291, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_60 :
    b6sl_02_odBoxOk 6
      ⟨1291, 1307, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_61 :
    b6sl_02_odBoxOk 6
      ⟨1307, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_62 :
    b6sl_02_odBoxOk 6
      ⟨1323, 1339, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_63 :
    b6sl_02_odBoxOk 6
      ⟨1339, 1355, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_64 :
    b6sl_02_odBoxOk 6
      ⟨1355, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_65 :
    b6sl_02_odBoxOk 6
      ⟨1363, 1371, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_66 :
    b6sl_02_odBoxOk 6
      ⟨1371, 1379, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_67 :
    b6sl_02_odBoxOk 6
      ⟨1379, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_68 :
    b6sl_02_odBoxOk 6
      ⟨1387, 1395, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_69 :
    b6sl_02_odBoxOk 6
      ⟨1395, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_70 :
    b6sl_02_odBoxOk 6
      ⟨1403, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_71 :
    b6sl_02_odBoxOk 6
      ⟨1411, 1419, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_72 :
    b6sl_02_odBoxOk 6
      ⟨1419, 1427, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_73 :
    b6sl_02_odBoxOk 6
      ⟨1427, 1435, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_74 :
    b6sl_02_odBoxOk 6
      ⟨1435, 1443, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_75 :
    b6sl_02_odBoxOk 6
      ⟨1443, 1451, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_76 :
    b6sl_02_odBoxOk 6
      ⟨1451, 1459, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_77 :
    b6sl_02_odBoxOk 6
      ⟨1459, 1467, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_78 :
    b6sl_02_odBoxOk 6
      ⟨1467, 1475, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_79 :
    b6sl_02_odBoxOk 6
      ⟨1475, 1483, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_80 :
    b6sl_02_odBoxOk 6
      ⟨1483, 1491, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_81 :
    b6sl_02_odBoxOk 6
      ⟨1491, 1499, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_82 :
    b6sl_02_odBoxOk 6
      ⟨1499, 1507, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_83 :
    b6sl_02_odBoxOk 6
      ⟨1507, 1515, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_84 :
    b6sl_02_odBoxOk 6
      ⟨1515, 1523, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_85 :
    b6sl_02_odBoxOk 6
      ⟨1523, 1531, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_86 :
    b6sl_02_odBoxOk 6
      ⟨1531, 1539, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_87 :
    b6sl_02_odBoxOk 6
      ⟨1539, 1547, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_88 :
    b6sl_02_odBoxOk 6
      ⟨1547, 1555, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_89 :
    b6sl_02_odBoxOk 6
      ⟨1555, 1563, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_90 :
    b6sl_02_odBoxOk 6
      ⟨1563, 1571, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_91 :
    b6sl_02_odBoxOk 6
      ⟨1571, 1579, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_92 :
    b6sl_02_odBoxOk 6
      ⟨1579, 1587, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_93 :
    b6sl_02_odBoxOk 6
      ⟨1587, 1595, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_94 :
    b6sl_02_odBoxOk 6
      ⟨1595, 1603, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_95 :
    b6sl_02_odBoxOk 6
      ⟨1603, 1619, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_96 :
    b6sl_02_odBoxOk 6
      ⟨1619, 1635, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_97 :
    b6sl_02_odBoxOk 6
      ⟨1635, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_98 :
    b6sl_02_odBoxOk 6
      ⟨1651, 1667, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_99 :
    b6sl_02_odBoxOk 6
      ⟨1667, 1683, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_100 :
    b6sl_02_odBoxOk 6
      ⟨1683, 1699, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_101 :
    b6sl_02_odBoxOk 6
      ⟨1699, 1715, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_102 :
    b6sl_02_odBoxOk 6
      ⟨1715, 1731, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_103 :
    b6sl_02_odBoxOk 6
      ⟨1731, 1747, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_104 :
    b6sl_02_odBoxOk 6
      ⟨1747, 1763, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_105 :
    b6sl_02_odBoxOk 6
      ⟨1763, 1779, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_106 :
    b6sl_02_odBoxOk 6
      ⟨1779, 1811, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_107 :
    b6sl_02_odBoxOk 6
      ⟨1811, 1843, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_108 :
    b6sl_02_odBoxOk 6
      ⟨1843, 1875, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_109 :
    b6sl_02_odBoxOk 6
      ⟨1875, 1907, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_110 :
    b6sl_02_odBoxOk 6
      ⟨1907, 1939, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_111 :
    b6sl_02_odBoxOk 6
      ⟨1939, 1971, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_112 :
    b6sl_02_odBoxOk 6
      ⟨1971, 2003, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_113 :
    b6sl_02_odBoxOk 6
      ⟨2003, 2035, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_114 :
    b6sl_02_odBoxOk 6
      ⟨2035, 2067, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_115 :
    b6sl_02_odBoxOk 6
      ⟨2067, 2099, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_116 :
    b6sl_02_odBoxOk 6
      ⟨2099, 2131, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_117 :
    b6sl_02_odBoxOk 6
      ⟨2131, 2163, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_118 :
    b6sl_02_odBoxOk 6
      ⟨2163, 2227, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_119 :
    b6sl_02_odBoxOk 6
      ⟨2227, 2291, 128, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_120 :
    b6sl_02_odBoxOk 6
      ⟨2291, 2355, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_121 :
    b6sl_02_odBoxOk 6
      ⟨2355, 2419, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_122 :
    b6sl_02_odBoxOk 6
      ⟨2419, 2483, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_123 :
    b6sl_02_odBoxOk 6
      ⟨2483, 2547, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_124 :
    b6sl_02_odBoxOk 6
      ⟨2547, 2611, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_125 :
    b6sl_02_odBoxOk 6
      ⟨2611, 2675, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_126 :
    b6sl_02_odBoxOk 6
      ⟨2675, 2739, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_127 :
    b6sl_02_odBoxOk 6
      ⟨2739, 2803, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_128 :
    b6sl_02_odBoxOk 6
      ⟨2803, 2867, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_129 :
    b6sl_02_odBoxOk 6
      ⟨2867, 2931, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_130 :
    b6sl_02_odBoxOk 6
      ⟨2931, 2995, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_131 :
    b6sl_02_odBoxOk 6
      ⟨2995, 3123, 128, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_132 :
    b6sl_02_odBoxOk 6
      ⟨3123, 3251, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_133 :
    b6sl_02_odBoxOk 6
      ⟨3251, 3379, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_134 :
    b6sl_02_odBoxOk 6
      ⟨3379, 3507, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_135 :
    b6sl_02_odBoxOk 6
      ⟨3507, 3635, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_136 :
    b6sl_02_odBoxOk 6
      ⟨3635, 3763, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_137 :
    b6sl_02_odBoxOk 6
      ⟨3763, 3891, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_138 :
    b6sl_02_odBoxOk 6
      ⟨3891, 4019, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_139 :
    b6sl_02_odBoxOk 6
      ⟨4019, 4147, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_140 :
    b6sl_02_odBoxOk 6
      ⟨4147, 4275, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_141 :
    b6sl_02_odBoxOk 6
      ⟨4275, 4403, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_142 :
    b6sl_02_odBoxOk 6
      ⟨4403, 4531, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_143 :
    b6sl_02_odBoxOk 6
      ⟨4531, 4659, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_144 :
    b6sl_02_odBoxOk 6
      ⟨4659, 4787, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_145 :
    b6sl_02_odBoxOk 6
      ⟨4787, 5043, 128, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_146 :
    b6sl_02_odBoxOk 6
      ⟨5043, 5299, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_147 :
    b6sl_02_odBoxOk 6
      ⟨5299, 5555, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_148 :
    b6sl_02_odBoxOk 6
      ⟨5555, 5811, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_149 :
    b6sl_02_odBoxOk 6
      ⟨11622, 11955, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_150 :
    b6sl_02_odBoxOk 6
      ⟨11955, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 6
      48 1
      1291 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 6
      48 1
      7 1 (b6sl_02_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_59 <|
  hr
private theorem b6sl_02_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 6
      48 1
      2291 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 6
      48 1
      1291 128 (b6sl_02_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_119 <|
  hr
private theorem b6sl_02_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 6
      48 1
      2291 128 b6sl_02_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od6_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_02_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 6
      48 1
      7 1 b6sl_02_od6_boxes = true :=
  b6sl_02_od6_ok_s0 <|
  b6sl_02_od6_ok_s1 <|
  b6sl_02_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
