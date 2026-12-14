/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AX01Core

/-!
# Mixed Odd Chunk 6 for `[0.517088,0.51735]x[1.39825,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r2ax_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2ax_01_od6_0 :
    b6r2ax_01_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_1 :
    b6r2ax_01_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_2 :
    b6r2ax_01_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_3 :
    b6r2ax_01_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_4 :
    b6r2ax_01_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_5 :
    b6r2ax_01_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_6 :
    b6r2ax_01_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_7 :
    b6r2ax_01_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_8 :
    b6r2ax_01_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_9 :
    b6r2ax_01_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_10 :
    b6r2ax_01_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_11 :
    b6r2ax_01_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_12 :
    b6r2ax_01_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_13 :
    b6r2ax_01_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_14 :
    b6r2ax_01_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_15 :
    b6r2ax_01_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_16 :
    b6r2ax_01_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_17 :
    b6r2ax_01_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_18 :
    b6r2ax_01_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_19 :
    b6r2ax_01_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_20 :
    b6r2ax_01_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_21 :
    b6r2ax_01_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_22 :
    b6r2ax_01_odBoxOk 6
      ⟨1014, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_23 :
    b6r2ax_01_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_24 :
    b6r2ax_01_odBoxOk 6
      ⟨1016, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_25 :
    b6r2ax_01_odBoxOk 6
      ⟨1017, 1018, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_26 :
    b6r2ax_01_odBoxOk 6
      ⟨1018, 1019, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_27 :
    b6r2ax_01_odBoxOk 6
      ⟨1019, 1020, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_28 :
    b6r2ax_01_odBoxOk 6
      ⟨1020, 1021, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_29 :
    b6r2ax_01_odBoxOk 6
      ⟨1021, 1023, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_30 :
    b6r2ax_01_odBoxOk 6
      ⟨1023, 1025, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_31 :
    b6r2ax_01_odBoxOk 6
      ⟨1025, 1027, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_32 :
    b6r2ax_01_odBoxOk 6
      ⟨1027, 1029, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_33 :
    b6r2ax_01_odBoxOk 6
      ⟨1029, 1033, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_34 :
    b6r2ax_01_odBoxOk 6
      ⟨1033, 1037, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_35 :
    b6r2ax_01_odBoxOk 6
      ⟨1037, 1041, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_36 :
    b6r2ax_01_odBoxOk 6
      ⟨1041, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_37 :
    b6r2ax_01_odBoxOk 6
      ⟨1045, 1049, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_38 :
    b6r2ax_01_odBoxOk 6
      ⟨1049, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_39 :
    b6r2ax_01_odBoxOk 6
      ⟨1053, 1061, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_40 :
    b6r2ax_01_odBoxOk 6
      ⟨1061, 1069, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_41 :
    b6r2ax_01_odBoxOk 6
      ⟨1069, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_42 :
    b6r2ax_01_odBoxOk 6
      ⟨1077, 1085, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_43 :
    b6r2ax_01_odBoxOk 6
      ⟨1085, 1093, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_44 :
    b6r2ax_01_odBoxOk 6
      ⟨1093, 1101, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_45 :
    b6r2ax_01_odBoxOk 6
      ⟨1101, 1109, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_46 :
    b6r2ax_01_odBoxOk 6
      ⟨1109, 1117, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_47 :
    b6r2ax_01_odBoxOk 6
      ⟨1117, 1125, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_48 :
    b6r2ax_01_odBoxOk 6
      ⟨1125, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_49 :
    b6r2ax_01_odBoxOk 6
      ⟨1133, 1149, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_50 :
    b6r2ax_01_odBoxOk 6
      ⟨1149, 1165, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_51 :
    b6r2ax_01_odBoxOk 6
      ⟨1165, 1181, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_52 :
    b6r2ax_01_odBoxOk 6
      ⟨1181, 1197, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_53 :
    b6r2ax_01_odBoxOk 6
      ⟨1197, 1213, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_54 :
    b6r2ax_01_odBoxOk 6
      ⟨1213, 1229, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_55 :
    b6r2ax_01_odBoxOk 6
      ⟨1229, 1245, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_56 :
    b6r2ax_01_odBoxOk 6
      ⟨1245, 1261, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_57 :
    b6r2ax_01_odBoxOk 6
      ⟨1261, 1277, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_58 :
    b6r2ax_01_odBoxOk 6
      ⟨1277, 1293, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_59 :
    b6r2ax_01_odBoxOk 6
      ⟨1293, 1309, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_60 :
    b6r2ax_01_odBoxOk 6
      ⟨1309, 1325, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_61 :
    b6r2ax_01_odBoxOk 6
      ⟨1325, 1341, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_62 :
    b6r2ax_01_odBoxOk 6
      ⟨1341, 1357, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_63 :
    b6r2ax_01_odBoxOk 6
      ⟨1357, 1373, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_64 :
    b6r2ax_01_odBoxOk 6
      ⟨1373, 1389, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_65 :
    b6r2ax_01_odBoxOk 6
      ⟨1389, 1405, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_66 :
    b6r2ax_01_odBoxOk 6
      ⟨1405, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_67 :
    b6r2ax_01_odBoxOk 6
      ⟨1413, 1421, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_68 :
    b6r2ax_01_odBoxOk 6
      ⟨1421, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_69 :
    b6r2ax_01_odBoxOk 6
      ⟨1429, 1437, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_70 :
    b6r2ax_01_odBoxOk 6
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_71 :
    b6r2ax_01_odBoxOk 6
      ⟨1445, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_72 :
    b6r2ax_01_odBoxOk 6
      ⟨1453, 1461, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_73 :
    b6r2ax_01_odBoxOk 6
      ⟨1461, 1469, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_74 :
    b6r2ax_01_odBoxOk 6
      ⟨1469, 1477, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_75 :
    b6r2ax_01_odBoxOk 6
      ⟨1477, 1485, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_76 :
    b6r2ax_01_odBoxOk 6
      ⟨1485, 1493, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_77 :
    b6r2ax_01_odBoxOk 6
      ⟨1493, 1501, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_78 :
    b6r2ax_01_odBoxOk 6
      ⟨1501, 1509, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_79 :
    b6r2ax_01_odBoxOk 6
      ⟨1509, 1513, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_80 :
    b6r2ax_01_odBoxOk 6
      ⟨1513, 1517, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_81 :
    b6r2ax_01_odBoxOk 6
      ⟨1517, 1521, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_82 :
    b6r2ax_01_odBoxOk 6
      ⟨1521, 1525, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_83 :
    b6r2ax_01_odBoxOk 6
      ⟨1525, 1529, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_84 :
    b6r2ax_01_odBoxOk 6
      ⟨1529, 1533, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_85 :
    b6r2ax_01_odBoxOk 6
      ⟨1533, 1537, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_86 :
    b6r2ax_01_odBoxOk 6
      ⟨1537, 1541, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_87 :
    b6r2ax_01_odBoxOk 6
      ⟨1541, 1543, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_88 :
    b6r2ax_01_odBoxOk 6
      ⟨1543, 1545, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_89 :
    b6r2ax_01_odBoxOk 6
      ⟨1545, 1547, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_90 :
    b6r2ax_01_odBoxOk 6
      ⟨1547, 1549, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_91 :
    b6r2ax_01_odBoxOk 6
      ⟨1549, 1551, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_92 :
    b6r2ax_01_odBoxOk 6
      ⟨1551, 1553, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_93 :
    b6r2ax_01_odBoxOk 6
      ⟨1553, 1555, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_94 :
    b6r2ax_01_odBoxOk 6
      ⟨1555, 1557, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_95 :
    b6r2ax_01_odBoxOk 6
      ⟨1557, 1559, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_96 :
    b6r2ax_01_odBoxOk 6
      ⟨1559, 1561, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_97 :
    b6r2ax_01_odBoxOk 6
      ⟨1561, 1563, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_98 :
    b6r2ax_01_odBoxOk 6
      ⟨1563, 1567, 128, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_99 :
    b6r2ax_01_odBoxOk 6
      ⟨1567, 1571, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_100 :
    b6r2ax_01_odBoxOk 6
      ⟨1571, 1575, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_101 :
    b6r2ax_01_odBoxOk 6
      ⟨1575, 1579, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_102 :
    b6r2ax_01_odBoxOk 6
      ⟨1579, 1583, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_103 :
    b6r2ax_01_odBoxOk 6
      ⟨1583, 1587, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_104 :
    b6r2ax_01_odBoxOk 6
      ⟨1587, 1591, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_105 :
    b6r2ax_01_odBoxOk 6
      ⟨1591, 1595, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_106 :
    b6r2ax_01_odBoxOk 6
      ⟨1595, 1603, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_107 :
    b6r2ax_01_odBoxOk 6
      ⟨1603, 1611, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_108 :
    b6r2ax_01_odBoxOk 6
      ⟨1611, 1619, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_109 :
    b6r2ax_01_odBoxOk 6
      ⟨1619, 1627, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_110 :
    b6r2ax_01_odBoxOk 6
      ⟨1627, 1635, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_111 :
    b6r2ax_01_odBoxOk 6
      ⟨1635, 1643, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_112 :
    b6r2ax_01_odBoxOk 6
      ⟨1643, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_113 :
    b6r2ax_01_odBoxOk 6
      ⟨1651, 1659, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_114 :
    b6r2ax_01_odBoxOk 6
      ⟨1659, 1675, 128, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_115 :
    b6r2ax_01_odBoxOk 6
      ⟨1675, 1691, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_116 :
    b6r2ax_01_odBoxOk 6
      ⟨1691, 1707, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_117 :
    b6r2ax_01_odBoxOk 6
      ⟨1707, 1723, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_118 :
    b6r2ax_01_odBoxOk 6
      ⟨1723, 1739, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_119 :
    b6r2ax_01_odBoxOk 6
      ⟨1739, 1755, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_120 :
    b6r2ax_01_odBoxOk 6
      ⟨1755, 1771, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_121 :
    b6r2ax_01_odBoxOk 6
      ⟨1771, 1787, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_122 :
    b6r2ax_01_odBoxOk 6
      ⟨1787, 1803, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_123 :
    b6r2ax_01_odBoxOk 6
      ⟨1803, 1819, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_124 :
    b6r2ax_01_odBoxOk 6
      ⟨1819, 1835, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_125 :
    b6r2ax_01_odBoxOk 6
      ⟨1835, 1867, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_126 :
    b6r2ax_01_odBoxOk 6
      ⟨1867, 1899, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_127 :
    b6r2ax_01_odBoxOk 6
      ⟨1899, 1931, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_128 :
    b6r2ax_01_odBoxOk 6
      ⟨1931, 1963, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_129 :
    b6r2ax_01_odBoxOk 6
      ⟨1963, 1995, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_130 :
    b6r2ax_01_odBoxOk 6
      ⟨1995, 2027, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_131 :
    b6r2ax_01_odBoxOk 6
      ⟨2027, 2059, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_132 :
    b6r2ax_01_odBoxOk 6
      ⟨2059, 2091, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_133 :
    b6r2ax_01_odBoxOk 6
      ⟨2091, 2123, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_134 :
    b6r2ax_01_odBoxOk 6
      ⟨2123, 2155, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_135 :
    b6r2ax_01_odBoxOk 6
      ⟨2155, 2187, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_136 :
    b6r2ax_01_odBoxOk 6
      ⟨2187, 2219, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_137 :
    b6r2ax_01_odBoxOk 6
      ⟨2219, 2251, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_138 :
    b6r2ax_01_odBoxOk 6
      ⟨2251, 2315, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_139 :
    b6r2ax_01_odBoxOk 6
      ⟨2315, 2379, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_140 :
    b6r2ax_01_odBoxOk 6
      ⟨2379, 2443, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_141 :
    b6r2ax_01_odBoxOk 6
      ⟨2443, 2507, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_142 :
    b6r2ax_01_odBoxOk 6
      ⟨2507, 2571, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_143 :
    b6r2ax_01_odBoxOk 6
      ⟨2571, 2635, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_144 :
    b6r2ax_01_odBoxOk 6
      ⟨2635, 2699, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_145 :
    b6r2ax_01_odBoxOk 6
      ⟨2699, 2763, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_146 :
    b6r2ax_01_odBoxOk 6
      ⟨2763, 2827, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_147 :
    b6r2ax_01_odBoxOk 6
      ⟨2827, 2891, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_148 :
    b6r2ax_01_odBoxOk 6
      ⟨2891, 2955, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_149 :
    b6r2ax_01_odBoxOk 6
      ⟨2955, 3019, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_150 :
    b6r2ax_01_odBoxOk 6
      ⟨3019, 3083, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_151 :
    b6r2ax_01_odBoxOk 6
      ⟨3083, 3147, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_152 :
    b6r2ax_01_odBoxOk 6
      ⟨3147, 3211, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_153 :
    b6r2ax_01_odBoxOk 6
      ⟨3211, 3339, 128, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_154 :
    b6r2ax_01_odBoxOk 6
      ⟨3339, 3467, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_155 :
    b6r2ax_01_odBoxOk 6
      ⟨3467, 3595, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_156 :
    b6r2ax_01_odBoxOk 6
      ⟨3595, 3723, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_157 :
    b6r2ax_01_odBoxOk 6
      ⟨3723, 3851, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_158 :
    b6r2ax_01_odBoxOk 6
      ⟨3851, 3979, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_159 :
    b6r2ax_01_odBoxOk 6
      ⟨3979, 4107, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_160 :
    b6r2ax_01_odBoxOk 6
      ⟨4107, 4235, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_161 :
    b6r2ax_01_odBoxOk 6
      ⟨4235, 4363, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_162 :
    b6r2ax_01_odBoxOk 6
      ⟨4363, 4491, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_163 :
    b6r2ax_01_odBoxOk 6
      ⟨4491, 4619, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_164 :
    b6r2ax_01_odBoxOk 6
      ⟨4619, 4747, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_165 :
    b6r2ax_01_odBoxOk 6
      ⟨4747, 4875, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_166 :
    b6r2ax_01_odBoxOk 6
      ⟨4875, 5003, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_167 :
    b6r2ax_01_odBoxOk 6
      ⟨5003, 5131, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_168 :
    b6r2ax_01_odBoxOk 6
      ⟨5131, 5259, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_169 :
    b6r2ax_01_odBoxOk 6
      ⟨5259, 5387, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_170 :
    b6r2ax_01_odBoxOk 6
      ⟨5387, 5643, 128, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_171 :
    b6r2ax_01_odBoxOk 6
      ⟨11286, 11787, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_172 :
    b6r2ax_01_odBoxOk 6
      ⟨11787, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2ax_01_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2ax_01_pPos b6r2ax_01_pNeg b6r2ax_01_pPosCol b6r2ax_01_pNegCol
      41367 41388 111860 111880 80000 6
      48 1
      1309 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2ax_01_pPos b6r2ax_01_pNeg b6r2ax_01_pPosCol b6r2ax_01_pNegCol
      41367 41388 111860 111880 80000 6
      48 1
      7 1 (b6r2ax_01_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_59 <|
  hr
private theorem b6r2ax_01_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2ax_01_pPos b6r2ax_01_pNeg b6r2ax_01_pPosCol b6r2ax_01_pNegCol
      41367 41388 111860 111880 80000 6
      48 1
      1755 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2ax_01_pPos b6r2ax_01_pNeg b6r2ax_01_pPosCol b6r2ax_01_pNegCol
      41367 41388 111860 111880 80000 6
      48 1
      1309 128 (b6r2ax_01_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_119 <|
  hr
private theorem b6r2ax_01_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2ax_01_pPos b6r2ax_01_pNeg b6r2ax_01_pPosCol b6r2ax_01_pNegCol
      41367 41388 111860 111880 80000 6
      48 1
      1755 128 b6r2ax_01_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2ax_01_od6_172 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2ax_01_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2ax_01_pPos b6r2ax_01_pNeg b6r2ax_01_pPosCol b6r2ax_01_pNegCol
      41367 41388 111860 111880 80000 6
      48 1
      7 1 b6r2ax_01_od6_boxes = true :=
  b6r2ax_01_od6_ok_s0 <|
  b6r2ax_01_od6_ok_s1 <|
  b6r2ax_01_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
