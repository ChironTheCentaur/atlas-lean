/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.516875]x[1.39625,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t06u_01bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01bbba_od6_0 :
    m9t06u_01bbba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_1 :
    m9t06u_01bbba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_2 :
    m9t06u_01bbba_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_3 :
    m9t06u_01bbba_odBoxOk 6
      ⟨58, 59, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_4 :
    m9t06u_01bbba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_5 :
    m9t06u_01bbba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_6 :
    m9t06u_01bbba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_7 :
    m9t06u_01bbba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_8 :
    m9t06u_01bbba_odBoxOk 6
      ⟨122, 123, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_9 :
    m9t06u_01bbba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_10 :
    m9t06u_01bbba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_11 :
    m9t06u_01bbba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_12 :
    m9t06u_01bbba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_13 :
    m9t06u_01bbba_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_14 :
    m9t06u_01bbba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_15 :
    m9t06u_01bbba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_16 :
    m9t06u_01bbba_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_17 :
    m9t06u_01bbba_odBoxOk 6
      ⟨505, 506, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_18 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_19 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1013, 1014, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_20 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_21 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_22 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1016, 1017, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_23 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1017, 1018, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_24 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1018, 1019, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_25 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1019, 1021, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_26 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1021, 1023, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_27 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1023, 1025, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_28 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1025, 1029, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_29 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1029, 1033, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_30 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1033, 1037, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_31 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1037, 1041, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_32 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1041, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_33 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1045, 1053, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_34 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1053, 1061, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_35 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1061, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_36 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1069, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_37 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1077, 1085, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_38 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1085, 1093, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_39 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1093, 1101, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_40 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1101, 1117, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_41 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1117, 1133, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_42 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1133, 1149, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_43 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1149, 1165, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_44 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1165, 1181, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_45 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1181, 1197, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_46 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1197, 1213, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_47 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1213, 1229, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_48 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_49 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_50 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1261, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_51 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1277, 1293, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_52 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1293, 1309, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_53 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1309, 1325, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_54 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1325, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_55 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1341, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_56 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1357, 1373, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_57 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1373, 1389, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_58 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1389, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_59 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1405, 1421, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_60 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1421, 1437, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_61 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1437, 1453, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_62 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_63 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1461, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_64 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1469, 1477, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_65 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1477, 1485, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_66 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1485, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_67 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1493, 1501, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_68 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1501, 1509, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_69 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1509, 1517, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_70 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1517, 1525, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_71 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1525, 1529, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_72 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1529, 1533, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_73 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1533, 1537, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_74 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1537, 1541, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_75 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1541, 1545, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_76 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1545, 1549, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_77 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1549, 1553, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_78 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1553, 1557, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_79 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1557, 1561, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_80 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1561, 1565, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_81 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1565, 1569, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_82 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1569, 1573, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_83 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1573, 1577, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_84 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1577, 1581, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_85 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1581, 1585, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_86 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1585, 1589, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_87 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1589, 1593, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_88 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1593, 1601, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_89 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1601, 1609, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_90 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1609, 1617, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_91 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1617, 1625, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_92 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1625, 1633, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_93 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1633, 1641, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_94 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1641, 1649, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_95 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1649, 1665, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_96 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1665, 1681, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_97 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1681, 1697, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_98 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1697, 1713, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_99 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1713, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_100 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1729, 1745, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_101 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1745, 1761, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_102 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1761, 1777, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_103 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1777, 1793, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_104 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1793, 1825, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_105 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1825, 1857, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_106 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1857, 1889, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_107 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1889, 1921, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_108 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1921, 1953, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_109 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1953, 1985, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_110 :
    m9t06u_01bbba_odBoxOk 6
      ⟨1985, 2017, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_111 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2017, 2049, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_112 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2049, 2081, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_113 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2081, 2113, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_114 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2113, 2145, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_115 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2145, 2209, 128, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_116 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2209, 2273, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_117 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2273, 2337, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_118 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2337, 2401, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_119 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2401, 2465, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_120 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2465, 2529, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_121 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2529, 2593, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_122 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2593, 2657, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_123 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2657, 2721, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_124 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2721, 2785, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_125 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2785, 2849, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_126 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2849, 2913, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_127 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2913, 2977, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_128 :
    m9t06u_01bbba_odBoxOk 6
      ⟨2977, 3041, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_129 :
    m9t06u_01bbba_odBoxOk 6
      ⟨3041, 3169, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_130 :
    m9t06u_01bbba_odBoxOk 6
      ⟨3169, 3297, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_131 :
    m9t06u_01bbba_odBoxOk 6
      ⟨3297, 3425, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_132 :
    m9t06u_01bbba_odBoxOk 6
      ⟨3425, 3553, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_133 :
    m9t06u_01bbba_odBoxOk 6
      ⟨3553, 3681, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_134 :
    m9t06u_01bbba_odBoxOk 6
      ⟨3681, 3809, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_135 :
    m9t06u_01bbba_odBoxOk 6
      ⟨3809, 3937, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_136 :
    m9t06u_01bbba_odBoxOk 6
      ⟨3937, 4065, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_137 :
    m9t06u_01bbba_odBoxOk 6
      ⟨4065, 4193, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_138 :
    m9t06u_01bbba_odBoxOk 6
      ⟨4193, 4321, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_139 :
    m9t06u_01bbba_odBoxOk 6
      ⟨4321, 4449, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_140 :
    m9t06u_01bbba_odBoxOk 6
      ⟨4449, 4577, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_141 :
    m9t06u_01bbba_odBoxOk 6
      ⟨4577, 4705, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_142 :
    m9t06u_01bbba_odBoxOk 6
      ⟨4705, 4833, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_143 :
    m9t06u_01bbba_odBoxOk 6
      ⟨4833, 4961, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_144 :
    m9t06u_01bbba_odBoxOk 6
      ⟨4961, 5089, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_145 :
    m9t06u_01bbba_odBoxOk 6
      ⟨5089, 5345, 128, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_146 :
    m9t06u_01bbba_odBoxOk 6
      ⟨5345, 5601, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_147 :
    m9t06u_01bbba_odBoxOk 6
      ⟨5601, 5857, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_148 :
    m9t06u_01bbba_odBoxOk 6
      ⟨5857, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbba_pPos m9t06u_01bbba_pNeg m9t06u_01bbba_pPosCol m9t06u_01bbba_pNegCol
      4134 4135 11170 11172 8000 6
      48 1
      1421 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbba_pPos m9t06u_01bbba_pNeg m9t06u_01bbba_pPosCol m9t06u_01bbba_pNegCol
      4134 4135 11170 11172 8000 6
      48 1
      7 1 (m9t06u_01bbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_59 <|
  hr
private theorem m9t06u_01bbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbba_pPos m9t06u_01bbba_pNeg m9t06u_01bbba_pPosCol m9t06u_01bbba_pNegCol
      4134 4135 11170 11172 8000 6
      48 1
      2465 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbba_pPos m9t06u_01bbba_pNeg m9t06u_01bbba_pPosCol m9t06u_01bbba_pNegCol
      4134 4135 11170 11172 8000 6
      48 1
      1421 128 (m9t06u_01bbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_119 <|
  hr
private theorem m9t06u_01bbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbba_pPos m9t06u_01bbba_pNeg m9t06u_01bbba_pPosCol m9t06u_01bbba_pNegCol
      4134 4135 11170 11172 8000 6
      48 1
      2465 128 m9t06u_01bbba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbba_od6_148 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06u_01bbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbba_pPos m9t06u_01bbba_pNeg m9t06u_01bbba_pPosCol m9t06u_01bbba_pNegCol
      4134 4135 11170 11172 8000 6
      48 1
      7 1 m9t06u_01bbba_od6_boxes = true :=
  m9t06u_01bbba_od6_ok_s0 <|
  m9t06u_01bbba_od6_ok_s1 <|
  m9t06u_01bbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
