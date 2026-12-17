/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A05aCore

/-!
# Mixed Odd Chunk 6 for `[0.51735,0.517525]x[1.39825,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r3a_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_05a_od6_0 :
    b6r3a_05a_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_1 :
    b6r3a_05a_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_2 :
    b6r3a_05a_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_3 :
    b6r3a_05a_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_4 :
    b6r3a_05a_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_5 :
    b6r3a_05a_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_6 :
    b6r3a_05a_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_7 :
    b6r3a_05a_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_8 :
    b6r3a_05a_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_9 :
    b6r3a_05a_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_10 :
    b6r3a_05a_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_11 :
    b6r3a_05a_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_12 :
    b6r3a_05a_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_13 :
    b6r3a_05a_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_14 :
    b6r3a_05a_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_15 :
    b6r3a_05a_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_16 :
    b6r3a_05a_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_17 :
    b6r3a_05a_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_18 :
    b6r3a_05a_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_19 :
    b6r3a_05a_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_20 :
    b6r3a_05a_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_21 :
    b6r3a_05a_odBoxOk 6
      ⟨506, 507, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_22 :
    b6r3a_05a_odBoxOk 6
      ⟨1014, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_23 :
    b6r3a_05a_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_24 :
    b6r3a_05a_odBoxOk 6
      ⟨1016, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_25 :
    b6r3a_05a_odBoxOk 6
      ⟨1017, 1018, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_26 :
    b6r3a_05a_odBoxOk 6
      ⟨1018, 1019, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_27 :
    b6r3a_05a_odBoxOk 6
      ⟨1019, 1020, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_28 :
    b6r3a_05a_odBoxOk 6
      ⟨1020, 1021, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_29 :
    b6r3a_05a_odBoxOk 6
      ⟨1021, 1023, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_30 :
    b6r3a_05a_odBoxOk 6
      ⟨1023, 1025, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_31 :
    b6r3a_05a_odBoxOk 6
      ⟨1025, 1027, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_32 :
    b6r3a_05a_odBoxOk 6
      ⟨1027, 1029, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_33 :
    b6r3a_05a_odBoxOk 6
      ⟨1029, 1033, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_34 :
    b6r3a_05a_odBoxOk 6
      ⟨1033, 1037, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_35 :
    b6r3a_05a_odBoxOk 6
      ⟨1037, 1041, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_36 :
    b6r3a_05a_odBoxOk 6
      ⟨1041, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_37 :
    b6r3a_05a_odBoxOk 6
      ⟨1045, 1049, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_38 :
    b6r3a_05a_odBoxOk 6
      ⟨1049, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_39 :
    b6r3a_05a_odBoxOk 6
      ⟨1053, 1061, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_40 :
    b6r3a_05a_odBoxOk 6
      ⟨1061, 1069, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_41 :
    b6r3a_05a_odBoxOk 6
      ⟨1069, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_42 :
    b6r3a_05a_odBoxOk 6
      ⟨1077, 1085, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_43 :
    b6r3a_05a_odBoxOk 6
      ⟨1085, 1093, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_44 :
    b6r3a_05a_odBoxOk 6
      ⟨1093, 1101, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_45 :
    b6r3a_05a_odBoxOk 6
      ⟨1101, 1109, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_46 :
    b6r3a_05a_odBoxOk 6
      ⟨1109, 1117, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_47 :
    b6r3a_05a_odBoxOk 6
      ⟨1117, 1125, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_48 :
    b6r3a_05a_odBoxOk 6
      ⟨1125, 1133, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_49 :
    b6r3a_05a_odBoxOk 6
      ⟨1133, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_50 :
    b6r3a_05a_odBoxOk 6
      ⟨1141, 1157, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_51 :
    b6r3a_05a_odBoxOk 6
      ⟨1157, 1173, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_52 :
    b6r3a_05a_odBoxOk 6
      ⟨1173, 1189, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_53 :
    b6r3a_05a_odBoxOk 6
      ⟨1189, 1205, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_54 :
    b6r3a_05a_odBoxOk 6
      ⟨1205, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_55 :
    b6r3a_05a_odBoxOk 6
      ⟨1221, 1237, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_56 :
    b6r3a_05a_odBoxOk 6
      ⟨1237, 1253, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_57 :
    b6r3a_05a_odBoxOk 6
      ⟨1253, 1269, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_58 :
    b6r3a_05a_odBoxOk 6
      ⟨1269, 1285, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_59 :
    b6r3a_05a_odBoxOk 6
      ⟨1285, 1301, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_60 :
    b6r3a_05a_odBoxOk 6
      ⟨1301, 1317, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_61 :
    b6r3a_05a_odBoxOk 6
      ⟨1317, 1333, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_62 :
    b6r3a_05a_odBoxOk 6
      ⟨1333, 1349, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_63 :
    b6r3a_05a_odBoxOk 6
      ⟨1349, 1365, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_64 :
    b6r3a_05a_odBoxOk 6
      ⟨1365, 1381, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_65 :
    b6r3a_05a_odBoxOk 6
      ⟨1381, 1389, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_66 :
    b6r3a_05a_odBoxOk 6
      ⟨1389, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_67 :
    b6r3a_05a_odBoxOk 6
      ⟨1397, 1405, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_68 :
    b6r3a_05a_odBoxOk 6
      ⟨1405, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_69 :
    b6r3a_05a_odBoxOk 6
      ⟨1413, 1421, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_70 :
    b6r3a_05a_odBoxOk 6
      ⟨1421, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_71 :
    b6r3a_05a_odBoxOk 6
      ⟨1429, 1437, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_72 :
    b6r3a_05a_odBoxOk 6
      ⟨1437, 1445, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_73 :
    b6r3a_05a_odBoxOk 6
      ⟨1445, 1453, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_74 :
    b6r3a_05a_odBoxOk 6
      ⟨1453, 1461, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_75 :
    b6r3a_05a_odBoxOk 6
      ⟨1461, 1469, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_76 :
    b6r3a_05a_odBoxOk 6
      ⟨1469, 1477, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_77 :
    b6r3a_05a_odBoxOk 6
      ⟨1477, 1485, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_78 :
    b6r3a_05a_odBoxOk 6
      ⟨1485, 1493, 128, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_79 :
    b6r3a_05a_odBoxOk 6
      ⟨1493, 1497, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_80 :
    b6r3a_05a_odBoxOk 6
      ⟨1497, 1501, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_81 :
    b6r3a_05a_odBoxOk 6
      ⟨1501, 1505, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_82 :
    b6r3a_05a_odBoxOk 6
      ⟨1505, 1509, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_83 :
    b6r3a_05a_odBoxOk 6
      ⟨1509, 1513, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_84 :
    b6r3a_05a_odBoxOk 6
      ⟨1513, 1517, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_85 :
    b6r3a_05a_odBoxOk 6
      ⟨1517, 1521, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_86 :
    b6r3a_05a_odBoxOk 6
      ⟨1521, 1523, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_87 :
    b6r3a_05a_odBoxOk 6
      ⟨1523, 1525, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_88 :
    b6r3a_05a_odBoxOk 6
      ⟨1525, 1527, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_89 :
    b6r3a_05a_odBoxOk 6
      ⟨1527, 1529, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_90 :
    b6r3a_05a_odBoxOk 6
      ⟨1529, 1531, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_91 :
    b6r3a_05a_odBoxOk 6
      ⟨1531, 1533, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_92 :
    b6r3a_05a_odBoxOk 6
      ⟨1533, 1535, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_93 :
    b6r3a_05a_odBoxOk 6
      ⟨1535, 1537, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_94 :
    b6r3a_05a_odBoxOk 6
      ⟨1537, 1539, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_95 :
    b6r3a_05a_odBoxOk 6
      ⟨1539, 1541, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_96 :
    b6r3a_05a_odBoxOk 6
      ⟨1541, 1543, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_97 :
    b6r3a_05a_odBoxOk 6
      ⟨1543, 1545, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_98 :
    b6r3a_05a_odBoxOk 6
      ⟨1545, 1547, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_99 :
    b6r3a_05a_odBoxOk 6
      ⟨1547, 1551, 128, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_100 :
    b6r3a_05a_odBoxOk 6
      ⟨1551, 1555, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_101 :
    b6r3a_05a_odBoxOk 6
      ⟨1555, 1559, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_102 :
    b6r3a_05a_odBoxOk 6
      ⟨1559, 1563, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_103 :
    b6r3a_05a_odBoxOk 6
      ⟨1563, 1567, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_104 :
    b6r3a_05a_odBoxOk 6
      ⟨1567, 1571, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_105 :
    b6r3a_05a_odBoxOk 6
      ⟨1571, 1575, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_106 :
    b6r3a_05a_odBoxOk 6
      ⟨1575, 1583, 128, 36, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_107 :
    b6r3a_05a_odBoxOk 6
      ⟨1583, 1591, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_108 :
    b6r3a_05a_odBoxOk 6
      ⟨1591, 1599, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_109 :
    b6r3a_05a_odBoxOk 6
      ⟨1599, 1607, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_110 :
    b6r3a_05a_odBoxOk 6
      ⟨1607, 1615, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_111 :
    b6r3a_05a_odBoxOk 6
      ⟨1615, 1623, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_112 :
    b6r3a_05a_odBoxOk 6
      ⟨1623, 1631, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_113 :
    b6r3a_05a_odBoxOk 6
      ⟨1631, 1639, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_114 :
    b6r3a_05a_odBoxOk 6
      ⟨1639, 1647, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_115 :
    b6r3a_05a_odBoxOk 6
      ⟨1647, 1663, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_116 :
    b6r3a_05a_odBoxOk 6
      ⟨1663, 1679, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_117 :
    b6r3a_05a_odBoxOk 6
      ⟨1679, 1695, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_118 :
    b6r3a_05a_odBoxOk 6
      ⟨1695, 1711, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_119 :
    b6r3a_05a_odBoxOk 6
      ⟨1711, 1727, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_120 :
    b6r3a_05a_odBoxOk 6
      ⟨1727, 1743, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_121 :
    b6r3a_05a_odBoxOk 6
      ⟨1743, 1759, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_122 :
    b6r3a_05a_odBoxOk 6
      ⟨1759, 1775, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_123 :
    b6r3a_05a_odBoxOk 6
      ⟨1775, 1791, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_124 :
    b6r3a_05a_odBoxOk 6
      ⟨1791, 1807, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_125 :
    b6r3a_05a_odBoxOk 6
      ⟨1807, 1823, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_126 :
    b6r3a_05a_odBoxOk 6
      ⟨1823, 1855, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_127 :
    b6r3a_05a_odBoxOk 6
      ⟨1855, 1887, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_128 :
    b6r3a_05a_odBoxOk 6
      ⟨1887, 1919, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_129 :
    b6r3a_05a_odBoxOk 6
      ⟨1919, 1951, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_130 :
    b6r3a_05a_odBoxOk 6
      ⟨1951, 1983, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_131 :
    b6r3a_05a_odBoxOk 6
      ⟨1983, 2015, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_132 :
    b6r3a_05a_odBoxOk 6
      ⟨2015, 2047, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_133 :
    b6r3a_05a_odBoxOk 6
      ⟨2047, 2079, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_134 :
    b6r3a_05a_odBoxOk 6
      ⟨2079, 2111, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_135 :
    b6r3a_05a_odBoxOk 6
      ⟨2111, 2143, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_136 :
    b6r3a_05a_odBoxOk 6
      ⟨2143, 2175, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_137 :
    b6r3a_05a_odBoxOk 6
      ⟨2175, 2207, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_138 :
    b6r3a_05a_odBoxOk 6
      ⟨2207, 2239, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_139 :
    b6r3a_05a_odBoxOk 6
      ⟨2239, 2303, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_140 :
    b6r3a_05a_odBoxOk 6
      ⟨2303, 2367, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_141 :
    b6r3a_05a_odBoxOk 6
      ⟨2367, 2431, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_142 :
    b6r3a_05a_odBoxOk 6
      ⟨2431, 2495, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_143 :
    b6r3a_05a_odBoxOk 6
      ⟨2495, 2559, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_144 :
    b6r3a_05a_odBoxOk 6
      ⟨2559, 2623, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_145 :
    b6r3a_05a_odBoxOk 6
      ⟨2623, 2687, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_146 :
    b6r3a_05a_odBoxOk 6
      ⟨2687, 2751, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_147 :
    b6r3a_05a_odBoxOk 6
      ⟨2751, 2815, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_148 :
    b6r3a_05a_odBoxOk 6
      ⟨2815, 2879, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_149 :
    b6r3a_05a_odBoxOk 6
      ⟨2879, 2943, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_150 :
    b6r3a_05a_odBoxOk 6
      ⟨2943, 3007, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_151 :
    b6r3a_05a_odBoxOk 6
      ⟨3007, 3071, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_152 :
    b6r3a_05a_odBoxOk 6
      ⟨3071, 3135, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_153 :
    b6r3a_05a_odBoxOk 6
      ⟨3135, 3199, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_154 :
    b6r3a_05a_odBoxOk 6
      ⟨3199, 3327, 128, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_155 :
    b6r3a_05a_odBoxOk 6
      ⟨3327, 3455, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_156 :
    b6r3a_05a_odBoxOk 6
      ⟨3455, 3583, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_157 :
    b6r3a_05a_odBoxOk 6
      ⟨3583, 3711, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_158 :
    b6r3a_05a_odBoxOk 6
      ⟨3711, 3839, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_159 :
    b6r3a_05a_odBoxOk 6
      ⟨3839, 3967, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_160 :
    b6r3a_05a_odBoxOk 6
      ⟨3967, 4095, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_161 :
    b6r3a_05a_odBoxOk 6
      ⟨4095, 4223, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_162 :
    b6r3a_05a_odBoxOk 6
      ⟨4223, 4351, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_163 :
    b6r3a_05a_odBoxOk 6
      ⟨4351, 4479, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_164 :
    b6r3a_05a_odBoxOk 6
      ⟨4479, 4607, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_165 :
    b6r3a_05a_odBoxOk 6
      ⟨4607, 4735, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_166 :
    b6r3a_05a_odBoxOk 6
      ⟨4735, 4863, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_167 :
    b6r3a_05a_odBoxOk 6
      ⟨4863, 4991, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_168 :
    b6r3a_05a_odBoxOk 6
      ⟨4991, 5119, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_169 :
    b6r3a_05a_odBoxOk 6
      ⟨5119, 5247, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_170 :
    b6r3a_05a_odBoxOk 6
      ⟨5247, 5375, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_171 :
    b6r3a_05a_odBoxOk 6
      ⟨5375, 5631, 128, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_172 :
    b6r3a_05a_odBoxOk 6
      ⟨5631, 5887, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_173 :
    b6r3a_05a_odBoxOk 6
      ⟨5887, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 6
      48 1
      1301 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 6
      48 1
      7 1 (b6r3a_05a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_59 <|
  hr
private theorem b6r3a_05a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 6
      48 1
      1727 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 6
      48 1
      1301 128 (b6r3a_05a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_119 <|
  hr
private theorem b6r3a_05a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 6
      48 1
      1727 128 b6r3a_05a_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od6_173 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_05a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 6
      48 1
      7 1 b6r3a_05a_od6_boxes = true :=
  b6r3a_05a_od6_ok_s0 <|
  b6r3a_05a_od6_ok_s1 <|
  b6r3a_05a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
