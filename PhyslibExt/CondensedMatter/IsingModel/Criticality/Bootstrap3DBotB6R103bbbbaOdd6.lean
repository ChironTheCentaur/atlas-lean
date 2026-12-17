/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.518312,0.5184]x[1.39725,1.397375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r1_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03bbbba_od6_0 :
    b6r1_03bbbba_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_1 :
    b6r1_03bbbba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_2 :
    b6r1_03bbbba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_3 :
    b6r1_03bbbba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_4 :
    b6r1_03bbbba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_5 :
    b6r1_03bbbba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_6 :
    b6r1_03bbbba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_7 :
    b6r1_03bbbba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_8 :
    b6r1_03bbbba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_9 :
    b6r1_03bbbba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_10 :
    b6r1_03bbbba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_11 :
    b6r1_03bbbba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_12 :
    b6r1_03bbbba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_13 :
    b6r1_03bbbba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_14 :
    b6r1_03bbbba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_15 :
    b6r1_03bbbba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_16 :
    b6r1_03bbbba_odBoxOk 6
      ⟨250, 251, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_17 :
    b6r1_03bbbba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_18 :
    b6r1_03bbbba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_19 :
    b6r1_03bbbba_odBoxOk 6
      ⟨504, 505, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_20 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1010, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_21 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1011, 1012, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_22 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_23 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1013, 1014, 128, 41, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_24 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2028, 2029, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_25 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2029, 2030, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_26 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2030, 2031, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_27 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2031, 2032, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_28 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1016, 1017, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_29 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1017, 1018, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_30 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1018, 1019, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_31 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1019, 1021, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_32 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1021, 1023, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_33 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1023, 1025, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_34 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1025, 1027, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_35 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1027, 1031, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_36 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1031, 1035, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_37 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1035, 1039, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_38 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1039, 1043, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_39 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1043, 1047, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_40 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1047, 1055, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_41 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1055, 1063, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_42 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1063, 1071, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_43 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1071, 1079, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_44 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1079, 1087, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_45 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_46 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1095, 1103, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_47 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1103, 1111, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_48 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1111, 1119, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_49 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1119, 1135, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_50 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1135, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_51 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1151, 1167, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_52 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1167, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_53 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1183, 1199, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_54 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1199, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_55 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1215, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_56 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1231, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_57 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1247, 1263, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_58 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_59 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1279, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_60 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1295, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_61 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1311, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_62 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1327, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_63 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1343, 1359, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_64 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1359, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_65 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1375, 1391, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_66 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1391, 1407, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_67 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1407, 1423, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_68 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1423, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_69 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1431, 1439, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_70 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1439, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_71 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1447, 1455, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_72 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1455, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_73 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1463, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_74 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1471, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_75 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1479, 1487, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_76 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1487, 1495, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_77 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1495, 1503, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_78 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1503, 1511, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_79 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1511, 1519, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_80 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1519, 1523, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_81 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1523, 1527, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_82 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1527, 1531, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_83 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1531, 1535, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_84 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1535, 1539, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_85 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1539, 1543, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_86 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1543, 1547, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_87 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1547, 1551, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_88 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1551, 1553, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_89 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1553, 1555, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_90 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1555, 1557, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_91 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1557, 1559, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_92 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1559, 1561, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_93 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1561, 1563, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_94 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1563, 1565, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_95 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1565, 1567, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_96 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1567, 1569, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_97 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1569, 1571, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_98 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1571, 1573, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_99 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1573, 1577, 128, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_100 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1577, 1581, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_101 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1581, 1585, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_102 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1585, 1589, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_103 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1589, 1593, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_104 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1593, 1597, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_105 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1597, 1601, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_106 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1601, 1609, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_107 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1609, 1617, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_108 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1617, 1625, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_109 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1625, 1633, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_110 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1633, 1641, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_111 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1641, 1649, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_112 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1649, 1657, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_113 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1657, 1665, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_114 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1665, 1681, 128, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_115 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1681, 1697, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_116 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1697, 1713, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_117 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1713, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_118 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1729, 1745, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_119 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1745, 1761, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_120 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1761, 1777, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_121 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1777, 1793, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_122 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1793, 1809, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_123 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1809, 1825, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_124 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1825, 1857, 128, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_125 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1857, 1889, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_126 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1889, 1921, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_127 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1921, 1953, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_128 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1953, 1985, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_129 :
    b6r1_03bbbba_odBoxOk 6
      ⟨1985, 2017, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_130 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2017, 2049, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_131 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2049, 2081, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_132 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2081, 2113, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_133 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2113, 2145, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_134 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2145, 2177, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_135 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2177, 2209, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_136 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2209, 2273, 128, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_137 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2273, 2337, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_138 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2337, 2401, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_139 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2401, 2465, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_140 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2465, 2529, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_141 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2529, 2593, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_142 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2593, 2657, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_143 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2657, 2721, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_144 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2721, 2785, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_145 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2785, 2849, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_146 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2849, 2913, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_147 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2913, 2977, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_148 :
    b6r1_03bbbba_odBoxOk 6
      ⟨2977, 3041, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_149 :
    b6r1_03bbbba_odBoxOk 6
      ⟨3041, 3105, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_150 :
    b6r1_03bbbba_odBoxOk 6
      ⟨3105, 3233, 128, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_151 :
    b6r1_03bbbba_odBoxOk 6
      ⟨3233, 3361, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_152 :
    b6r1_03bbbba_odBoxOk 6
      ⟨3361, 3489, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_153 :
    b6r1_03bbbba_odBoxOk 6
      ⟨3489, 3617, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_154 :
    b6r1_03bbbba_odBoxOk 6
      ⟨3617, 3745, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_155 :
    b6r1_03bbbba_odBoxOk 6
      ⟨3745, 3873, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_156 :
    b6r1_03bbbba_odBoxOk 6
      ⟨3873, 4001, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_157 :
    b6r1_03bbbba_odBoxOk 6
      ⟨4001, 4129, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_158 :
    b6r1_03bbbba_odBoxOk 6
      ⟨4129, 4257, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_159 :
    b6r1_03bbbba_odBoxOk 6
      ⟨4257, 4385, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_160 :
    b6r1_03bbbba_odBoxOk 6
      ⟨4385, 4513, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_161 :
    b6r1_03bbbba_odBoxOk 6
      ⟨4513, 4641, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_162 :
    b6r1_03bbbba_odBoxOk 6
      ⟨4641, 4769, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_163 :
    b6r1_03bbbba_odBoxOk 6
      ⟨4769, 4897, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_164 :
    b6r1_03bbbba_odBoxOk 6
      ⟨4897, 5025, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_165 :
    b6r1_03bbbba_odBoxOk 6
      ⟨5025, 5281, 128, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_166 :
    b6r1_03bbbba_odBoxOk 6
      ⟨5281, 5537, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_167 :
    b6r1_03bbbba_odBoxOk 6
      ⟨5537, 5793, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_168 :
    b6r1_03bbbba_odBoxOk 6
      ⟨11586, 11937, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_169 :
    b6r1_03bbbba_odBoxOk 6
      ⟨11937, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_pPos b6r1_03bbbba_pNeg b6r1_03bbbba_pPosCol b6r1_03bbbba_pNegCol
      41465 41472 111780 111790 80000 6
      48 1
      1295 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_pPos b6r1_03bbbba_pNeg b6r1_03bbbba_pPosCol b6r1_03bbbba_pNegCol
      41465 41472 111780 111790 80000 6
      48 1
      7 1 (b6r1_03bbbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_59 <|
  hr
private theorem b6r1_03bbbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_pPos b6r1_03bbbba_pNeg b6r1_03bbbba_pPosCol b6r1_03bbbba_pNegCol
      41465 41472 111780 111790 80000 6
      48 1
      1761 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_pPos b6r1_03bbbba_pNeg b6r1_03bbbba_pPosCol b6r1_03bbbba_pNegCol
      41465 41472 111780 111790 80000 6
      48 1
      1295 128 (b6r1_03bbbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_119 <|
  hr
private theorem b6r1_03bbbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_pPos b6r1_03bbbba_pNeg b6r1_03bbbba_pPosCol b6r1_03bbbba_pNegCol
      41465 41472 111780 111790 80000 6
      48 1
      1761 128 b6r1_03bbbba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_od6_169 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_03bbbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_pPos b6r1_03bbbba_pNeg b6r1_03bbbba_pPosCol b6r1_03bbbba_pNegCol
      41465 41472 111780 111790 80000 6
      48 1
      7 1 b6r1_03bbbba_od6_boxes = true :=
  b6r1_03bbbba_od6_ok_s0 <|
  b6r1_03bbbba_od6_ok_s1 <|
  b6r1_03bbbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
