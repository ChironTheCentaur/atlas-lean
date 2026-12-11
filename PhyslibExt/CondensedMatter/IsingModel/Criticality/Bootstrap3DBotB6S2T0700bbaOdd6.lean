/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.518225,0.5184]x[1.3955,1.39575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6s2t7_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00bba_od6_0 :
    b6s2t7_00bba_odBoxOk 6
      ⟨56, 57, 8, 41, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_1 :
    b6s2t7_00bba_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_2 :
    b6s2t7_00bba_odBoxOk 6
      ⟨58, 59, 8, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_3 :
    b6s2t7_00bba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_4 :
    b6s2t7_00bba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_5 :
    b6s2t7_00bba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_6 :
    b6s2t7_00bba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_7 :
    b6s2t7_00bba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_8 :
    b6s2t7_00bba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_9 :
    b6s2t7_00bba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_10 :
    b6s2t7_00bba_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_11 :
    b6s2t7_00bba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_12 :
    b6s2t7_00bba_odBoxOk 6
      ⟨249, 250, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_13 :
    b6s2t7_00bba_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_14 :
    b6s2t7_00bba_odBoxOk 6
      ⟨501, 502, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_15 :
    b6s2t7_00bba_odBoxOk 6
      ⟨502, 503, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_16 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1006, 1007, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_17 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1007, 1008, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_18 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2016, 2017, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_19 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2017, 2018, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_20 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2018, 2019, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_21 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2019, 2020, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_22 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1010, 1011, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_23 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1011, 1012, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_24 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_25 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1013, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_26 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1015, 1017, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_27 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1017, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_28 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1019, 1023, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_29 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1023, 1027, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_30 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1027, 1031, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_31 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1031, 1035, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_32 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1035, 1039, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_33 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1039, 1047, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_34 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1047, 1055, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_35 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1055, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_36 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1063, 1071, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_37 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_38 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_39 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_40 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1095, 1111, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_41 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1111, 1127, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_42 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1127, 1143, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_43 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1143, 1159, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_44 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1159, 1175, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_45 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1175, 1191, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_46 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_47 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_48 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_49 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_50 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_51 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_52 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_53 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1303, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_54 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1319, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_55 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1335, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_56 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1351, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_57 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1367, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_58 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1383, 1399, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_59 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1399, 1415, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_60 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1415, 1431, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_61 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1431, 1447, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_62 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1447, 1455, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_63 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1455, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_64 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1463, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_65 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1471, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_66 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1479, 1487, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_67 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1487, 1495, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_68 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1495, 1503, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_69 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1503, 1511, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_70 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1511, 1519, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_71 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1519, 1527, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_72 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1527, 1535, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_73 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1535, 1543, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_74 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1543, 1547, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_75 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1547, 1551, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_76 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1551, 1555, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_77 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1555, 1559, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_78 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1559, 1563, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_79 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1563, 1567, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_80 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1567, 1571, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_81 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1571, 1575, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_82 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1575, 1579, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_83 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1579, 1587, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_84 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1587, 1595, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_85 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1595, 1603, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_86 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1603, 1611, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_87 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1611, 1619, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_88 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1619, 1627, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_89 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1627, 1635, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_90 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1635, 1643, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_91 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1643, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_92 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1651, 1667, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_93 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1667, 1683, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_94 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1683, 1699, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_95 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1699, 1715, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_96 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1715, 1731, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_97 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1731, 1747, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_98 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1747, 1763, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_99 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1763, 1779, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_100 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1779, 1795, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_101 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1795, 1827, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_102 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1827, 1859, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_103 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1859, 1891, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_104 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1891, 1923, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_105 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1923, 1955, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_106 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1955, 1987, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_107 :
    b6s2t7_00bba_odBoxOk 6
      ⟨1987, 2019, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_108 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2019, 2051, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_109 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2051, 2083, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_110 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2083, 2115, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_111 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2115, 2147, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_112 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2147, 2211, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_113 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2211, 2275, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_114 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2275, 2339, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_115 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2339, 2403, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_116 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2403, 2467, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_117 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2467, 2531, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_118 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2531, 2595, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_119 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2595, 2659, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_120 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2659, 2723, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_121 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2723, 2787, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_122 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2787, 2851, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_123 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2851, 2915, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_124 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2915, 2979, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_125 :
    b6s2t7_00bba_odBoxOk 6
      ⟨2979, 3107, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_126 :
    b6s2t7_00bba_odBoxOk 6
      ⟨3107, 3235, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_127 :
    b6s2t7_00bba_odBoxOk 6
      ⟨3235, 3363, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_128 :
    b6s2t7_00bba_odBoxOk 6
      ⟨3363, 3491, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_129 :
    b6s2t7_00bba_odBoxOk 6
      ⟨3491, 3619, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_130 :
    b6s2t7_00bba_odBoxOk 6
      ⟨3619, 3747, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_131 :
    b6s2t7_00bba_odBoxOk 6
      ⟨3747, 3875, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_132 :
    b6s2t7_00bba_odBoxOk 6
      ⟨3875, 4003, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_133 :
    b6s2t7_00bba_odBoxOk 6
      ⟨4003, 4131, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_134 :
    b6s2t7_00bba_odBoxOk 6
      ⟨4131, 4259, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_135 :
    b6s2t7_00bba_odBoxOk 6
      ⟨4259, 4387, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_136 :
    b6s2t7_00bba_odBoxOk 6
      ⟨4387, 4515, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_137 :
    b6s2t7_00bba_odBoxOk 6
      ⟨4515, 4643, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_138 :
    b6s2t7_00bba_odBoxOk 6
      ⟨4643, 4771, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_139 :
    b6s2t7_00bba_odBoxOk 6
      ⟨4771, 5027, 128, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_140 :
    b6s2t7_00bba_odBoxOk 6
      ⟨5027, 5283, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_141 :
    b6s2t7_00bba_odBoxOk 6
      ⟨5283, 5539, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_142 :
    b6s2t7_00bba_odBoxOk 6
      ⟨5539, 5795, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_143 :
    b6s2t7_00bba_odBoxOk 6
      ⟨11590, 11939, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_144 :
    b6s2t7_00bba_odBoxOk 6
      ⟨11939, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 6
      48 1
      1415 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 6
      48 1
      7 1 (b6s2t7_00bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_59 <|
  hr
private theorem b6s2t7_00bba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 6
      48 1
      2659 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 6
      48 1
      1415 128 (b6s2t7_00bba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_119 <|
  hr
private theorem b6s2t7_00bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 6
      48 1
      2659 128 b6s2t7_00bba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od6_144 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2t7_00bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 6
      48 1
      7 1 b6s2t7_00bba_od6_boxes = true :=
  b6s2t7_00bba_od6_ok_s0 <|
  b6s2t7_00bba_od6_ok_s1 <|
  b6s2t7_00bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
