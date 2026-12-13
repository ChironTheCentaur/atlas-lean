/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07aCore

/-!
# Mixed Odd Chunk 6 for `[0.51735,0.517525]x[1.39775,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6sh_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07a_od6_0 :
    b6sh_07a_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_1 :
    b6sh_07a_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_2 :
    b6sh_07a_odBoxOk 6
      ⟨57, 58, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_3 :
    b6sh_07a_odBoxOk 6
      ⟨58, 59, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_4 :
    b6sh_07a_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_5 :
    b6sh_07a_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_6 :
    b6sh_07a_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_7 :
    b6sh_07a_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_8 :
    b6sh_07a_odBoxOk 6
      ⟨122, 123, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_9 :
    b6sh_07a_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_10 :
    b6sh_07a_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_11 :
    b6sh_07a_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_12 :
    b6sh_07a_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_13 :
    b6sh_07a_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_14 :
    b6sh_07a_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_15 :
    b6sh_07a_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_16 :
    b6sh_07a_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_17 :
    b6sh_07a_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_18 :
    b6sh_07a_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_19 :
    b6sh_07a_odBoxOk 6
      ⟨1014, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_20 :
    b6sh_07a_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_21 :
    b6sh_07a_odBoxOk 6
      ⟨1016, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_22 :
    b6sh_07a_odBoxOk 6
      ⟨1017, 1018, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_23 :
    b6sh_07a_odBoxOk 6
      ⟨1018, 1019, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_24 :
    b6sh_07a_odBoxOk 6
      ⟨1019, 1020, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_25 :
    b6sh_07a_odBoxOk 6
      ⟨1020, 1021, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_26 :
    b6sh_07a_odBoxOk 6
      ⟨1021, 1023, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_27 :
    b6sh_07a_odBoxOk 6
      ⟨1023, 1025, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_28 :
    b6sh_07a_odBoxOk 6
      ⟨1025, 1027, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_29 :
    b6sh_07a_odBoxOk 6
      ⟨1027, 1029, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_30 :
    b6sh_07a_odBoxOk 6
      ⟨1029, 1033, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_31 :
    b6sh_07a_odBoxOk 6
      ⟨1033, 1037, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_32 :
    b6sh_07a_odBoxOk 6
      ⟨1037, 1041, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_33 :
    b6sh_07a_odBoxOk 6
      ⟨1041, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_34 :
    b6sh_07a_odBoxOk 6
      ⟨1045, 1049, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_35 :
    b6sh_07a_odBoxOk 6
      ⟨1049, 1057, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_36 :
    b6sh_07a_odBoxOk 6
      ⟨1057, 1065, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_37 :
    b6sh_07a_odBoxOk 6
      ⟨1065, 1073, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_38 :
    b6sh_07a_odBoxOk 6
      ⟨1073, 1081, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_39 :
    b6sh_07a_odBoxOk 6
      ⟨1081, 1089, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_40 :
    b6sh_07a_odBoxOk 6
      ⟨1089, 1097, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_41 :
    b6sh_07a_odBoxOk 6
      ⟨1097, 1105, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_42 :
    b6sh_07a_odBoxOk 6
      ⟨1105, 1113, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_43 :
    b6sh_07a_odBoxOk 6
      ⟨1113, 1121, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_44 :
    b6sh_07a_odBoxOk 6
      ⟨1121, 1129, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_45 :
    b6sh_07a_odBoxOk 6
      ⟨1129, 1145, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_46 :
    b6sh_07a_odBoxOk 6
      ⟨1145, 1161, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_47 :
    b6sh_07a_odBoxOk 6
      ⟨1161, 1177, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_48 :
    b6sh_07a_odBoxOk 6
      ⟨1177, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_49 :
    b6sh_07a_odBoxOk 6
      ⟨1193, 1209, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_50 :
    b6sh_07a_odBoxOk 6
      ⟨1209, 1225, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_51 :
    b6sh_07a_odBoxOk 6
      ⟨1225, 1241, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_52 :
    b6sh_07a_odBoxOk 6
      ⟨1241, 1257, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_53 :
    b6sh_07a_odBoxOk 6
      ⟨1257, 1273, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_54 :
    b6sh_07a_odBoxOk 6
      ⟨1273, 1289, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_55 :
    b6sh_07a_odBoxOk 6
      ⟨1289, 1305, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_56 :
    b6sh_07a_odBoxOk 6
      ⟨1305, 1321, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_57 :
    b6sh_07a_odBoxOk 6
      ⟨1321, 1337, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_58 :
    b6sh_07a_odBoxOk 6
      ⟨1337, 1353, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_59 :
    b6sh_07a_odBoxOk 6
      ⟨1353, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_60 :
    b6sh_07a_odBoxOk 6
      ⟨1369, 1385, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_61 :
    b6sh_07a_odBoxOk 6
      ⟨1385, 1401, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_62 :
    b6sh_07a_odBoxOk 6
      ⟨1401, 1409, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_63 :
    b6sh_07a_odBoxOk 6
      ⟨1409, 1417, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_64 :
    b6sh_07a_odBoxOk 6
      ⟨1417, 1425, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_65 :
    b6sh_07a_odBoxOk 6
      ⟨1425, 1433, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_66 :
    b6sh_07a_odBoxOk 6
      ⟨1433, 1441, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_67 :
    b6sh_07a_odBoxOk 6
      ⟨1441, 1449, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_68 :
    b6sh_07a_odBoxOk 6
      ⟨1449, 1457, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_69 :
    b6sh_07a_odBoxOk 6
      ⟨1457, 1465, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_70 :
    b6sh_07a_odBoxOk 6
      ⟨1465, 1473, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_71 :
    b6sh_07a_odBoxOk 6
      ⟨1473, 1481, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_72 :
    b6sh_07a_odBoxOk 6
      ⟨1481, 1489, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_73 :
    b6sh_07a_odBoxOk 6
      ⟨1489, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_74 :
    b6sh_07a_odBoxOk 6
      ⟨1493, 1497, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_75 :
    b6sh_07a_odBoxOk 6
      ⟨1497, 1501, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_76 :
    b6sh_07a_odBoxOk 6
      ⟨1501, 1505, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_77 :
    b6sh_07a_odBoxOk 6
      ⟨1505, 1509, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_78 :
    b6sh_07a_odBoxOk 6
      ⟨1509, 1513, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_79 :
    b6sh_07a_odBoxOk 6
      ⟨1513, 1517, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_80 :
    b6sh_07a_odBoxOk 6
      ⟨1517, 1521, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_81 :
    b6sh_07a_odBoxOk 6
      ⟨1521, 1523, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_82 :
    b6sh_07a_odBoxOk 6
      ⟨1523, 1525, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_83 :
    b6sh_07a_odBoxOk 6
      ⟨1525, 1527, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_84 :
    b6sh_07a_odBoxOk 6
      ⟨1527, 1529, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_85 :
    b6sh_07a_odBoxOk 6
      ⟨1529, 1531, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_86 :
    b6sh_07a_odBoxOk 6
      ⟨1531, 1533, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_87 :
    b6sh_07a_odBoxOk 6
      ⟨1533, 1535, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_88 :
    b6sh_07a_odBoxOk 6
      ⟨1535, 1537, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_89 :
    b6sh_07a_odBoxOk 6
      ⟨1537, 1539, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_90 :
    b6sh_07a_odBoxOk 6
      ⟨1539, 1541, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_91 :
    b6sh_07a_odBoxOk 6
      ⟨1541, 1543, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_92 :
    b6sh_07a_odBoxOk 6
      ⟨1543, 1545, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_93 :
    b6sh_07a_odBoxOk 6
      ⟨1545, 1549, 128, 36, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_94 :
    b6sh_07a_odBoxOk 6
      ⟨1549, 1553, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_95 :
    b6sh_07a_odBoxOk 6
      ⟨1553, 1557, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_96 :
    b6sh_07a_odBoxOk 6
      ⟨1557, 1561, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_97 :
    b6sh_07a_odBoxOk 6
      ⟨1561, 1565, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_98 :
    b6sh_07a_odBoxOk 6
      ⟨1565, 1569, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_99 :
    b6sh_07a_odBoxOk 6
      ⟨1569, 1573, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_100 :
    b6sh_07a_odBoxOk 6
      ⟨1573, 1581, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_101 :
    b6sh_07a_odBoxOk 6
      ⟨1581, 1589, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_102 :
    b6sh_07a_odBoxOk 6
      ⟨1589, 1597, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_103 :
    b6sh_07a_odBoxOk 6
      ⟨1597, 1605, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_104 :
    b6sh_07a_odBoxOk 6
      ⟨1605, 1613, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_105 :
    b6sh_07a_odBoxOk 6
      ⟨1613, 1621, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_106 :
    b6sh_07a_odBoxOk 6
      ⟨1621, 1629, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_107 :
    b6sh_07a_odBoxOk 6
      ⟨1629, 1637, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_108 :
    b6sh_07a_odBoxOk 6
      ⟨1637, 1653, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_109 :
    b6sh_07a_odBoxOk 6
      ⟨1653, 1669, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_110 :
    b6sh_07a_odBoxOk 6
      ⟨1669, 1685, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_111 :
    b6sh_07a_odBoxOk 6
      ⟨1685, 1701, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_112 :
    b6sh_07a_odBoxOk 6
      ⟨1701, 1717, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_113 :
    b6sh_07a_odBoxOk 6
      ⟨1717, 1733, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_114 :
    b6sh_07a_odBoxOk 6
      ⟨1733, 1749, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_115 :
    b6sh_07a_odBoxOk 6
      ⟨1749, 1765, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_116 :
    b6sh_07a_odBoxOk 6
      ⟨1765, 1781, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_117 :
    b6sh_07a_odBoxOk 6
      ⟨1781, 1797, 128, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_118 :
    b6sh_07a_odBoxOk 6
      ⟨1797, 1829, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_119 :
    b6sh_07a_odBoxOk 6
      ⟨1829, 1861, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_120 :
    b6sh_07a_odBoxOk 6
      ⟨1861, 1893, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_121 :
    b6sh_07a_odBoxOk 6
      ⟨1893, 1925, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_122 :
    b6sh_07a_odBoxOk 6
      ⟨1925, 1957, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_123 :
    b6sh_07a_odBoxOk 6
      ⟨1957, 1989, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_124 :
    b6sh_07a_odBoxOk 6
      ⟨1989, 2021, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_125 :
    b6sh_07a_odBoxOk 6
      ⟨2021, 2053, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_126 :
    b6sh_07a_odBoxOk 6
      ⟨2053, 2085, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_127 :
    b6sh_07a_odBoxOk 6
      ⟨2085, 2117, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_128 :
    b6sh_07a_odBoxOk 6
      ⟨2117, 2149, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_129 :
    b6sh_07a_odBoxOk 6
      ⟨2149, 2181, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_130 :
    b6sh_07a_odBoxOk 6
      ⟨2181, 2245, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_131 :
    b6sh_07a_odBoxOk 6
      ⟨2245, 2309, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_132 :
    b6sh_07a_odBoxOk 6
      ⟨2309, 2373, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_133 :
    b6sh_07a_odBoxOk 6
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_134 :
    b6sh_07a_odBoxOk 6
      ⟨2437, 2501, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_135 :
    b6sh_07a_odBoxOk 6
      ⟨2501, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_136 :
    b6sh_07a_odBoxOk 6
      ⟨2565, 2629, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_137 :
    b6sh_07a_odBoxOk 6
      ⟨2629, 2693, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_138 :
    b6sh_07a_odBoxOk 6
      ⟨2693, 2757, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_139 :
    b6sh_07a_odBoxOk 6
      ⟨2757, 2821, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_140 :
    b6sh_07a_odBoxOk 6
      ⟨2821, 2885, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_141 :
    b6sh_07a_odBoxOk 6
      ⟨2885, 2949, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_142 :
    b6sh_07a_odBoxOk 6
      ⟨2949, 3013, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_143 :
    b6sh_07a_odBoxOk 6
      ⟨3013, 3077, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_144 :
    b6sh_07a_odBoxOk 6
      ⟨3077, 3205, 128, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_145 :
    b6sh_07a_odBoxOk 6
      ⟨3205, 3333, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_146 :
    b6sh_07a_odBoxOk 6
      ⟨3333, 3461, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_147 :
    b6sh_07a_odBoxOk 6
      ⟨3461, 3589, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_148 :
    b6sh_07a_odBoxOk 6
      ⟨3589, 3717, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_149 :
    b6sh_07a_odBoxOk 6
      ⟨3717, 3845, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_150 :
    b6sh_07a_odBoxOk 6
      ⟨3845, 3973, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_151 :
    b6sh_07a_odBoxOk 6
      ⟨3973, 4101, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_152 :
    b6sh_07a_odBoxOk 6
      ⟨4101, 4229, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_153 :
    b6sh_07a_odBoxOk 6
      ⟨4229, 4357, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_154 :
    b6sh_07a_odBoxOk 6
      ⟨4357, 4485, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_155 :
    b6sh_07a_odBoxOk 6
      ⟨4485, 4613, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_156 :
    b6sh_07a_odBoxOk 6
      ⟨4613, 4741, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_157 :
    b6sh_07a_odBoxOk 6
      ⟨4741, 4869, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_158 :
    b6sh_07a_odBoxOk 6
      ⟨4869, 4997, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_159 :
    b6sh_07a_odBoxOk 6
      ⟨4997, 5253, 128, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_160 :
    b6sh_07a_odBoxOk 6
      ⟨5253, 5509, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_161 :
    b6sh_07a_odBoxOk 6
      ⟨5509, 5765, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_162 :
    b6sh_07a_odBoxOk 6
      ⟨11530, 11909, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_163 :
    b6sh_07a_odBoxOk 6
      ⟨11909, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 6
      48 1
      1369 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 6
      48 1
      7 1 (b6sh_07a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_59 <|
  hr
private theorem b6sh_07a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 6
      48 1
      1861 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 6
      48 1
      1369 128 (b6sh_07a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_119 <|
  hr
private theorem b6sh_07a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 6
      48 1
      1861 128 b6sh_07a_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od6_163 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 6
      48 1
      7 1 b6sh_07a_od6_boxes = true :=
  b6sh_07a_od6_ok_s0 <|
  b6sh_07a_od6_ok_s1 <|
  b6sh_07a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
