/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbaaCore

/-!
# Mixed Odd Chunk 6 for `[0.518225,0.518312]x[1.3935,1.39375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6p1d_00bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00bbaa_od6_0 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨56, 57, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_1 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_2 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨58, 59, 8, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_3 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_4 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_5 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_6 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_7 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_8 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_9 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_10 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_11 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_12 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨248, 249, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_13 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_14 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨499, 500, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_15 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨500, 501, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_16 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1002, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_17 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1003, 1004, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_18 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1004, 1005, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_19 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1005, 1006, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_20 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1006, 1007, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_21 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1007, 1009, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_22 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1009, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_23 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1011, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_24 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1013, 1015, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_25 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1015, 1019, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_26 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1019, 1023, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_27 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1023, 1027, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_28 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1027, 1031, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_29 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1031, 1039, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_30 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1039, 1047, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_31 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1047, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_32 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1055, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_33 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1063, 1071, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_34 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_35 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_36 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1087, 1103, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_37 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1103, 1119, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_38 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1119, 1135, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_39 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1135, 1151, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_40 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1151, 1167, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_41 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1167, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_42 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1183, 1199, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_43 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1199, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_44 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1215, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_45 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1231, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_46 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1247, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_47 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_48 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1279, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_49 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1295, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_50 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1311, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_51 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1327, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_52 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1343, 1359, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_53 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1359, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_54 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1375, 1391, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_55 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1391, 1407, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_56 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1407, 1423, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_57 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1423, 1439, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_58 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1439, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_59 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1447, 1455, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_60 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1455, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_61 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1463, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_62 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1471, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_63 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1479, 1487, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_64 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1487, 1495, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_65 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1495, 1503, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_66 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1503, 1511, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_67 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1511, 1519, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_68 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1519, 1527, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_69 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1527, 1535, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_70 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1535, 1543, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_71 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1543, 1551, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_72 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1551, 1559, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_73 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1559, 1567, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_74 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1567, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_75 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1575, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_76 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1583, 1591, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_77 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1591, 1599, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_78 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1599, 1615, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_79 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1615, 1631, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_80 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1631, 1647, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_81 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1647, 1663, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_82 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1663, 1679, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_83 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1679, 1695, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_84 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1695, 1711, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_85 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1711, 1727, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_86 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1727, 1743, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_87 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1743, 1775, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_88 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1775, 1807, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_89 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1807, 1839, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_90 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1839, 1871, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_91 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1871, 1903, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_92 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1903, 1935, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_93 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1935, 1967, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_94 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1967, 1999, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_95 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨1999, 2031, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_96 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2031, 2063, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_97 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2063, 2127, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_98 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2127, 2191, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_99 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2191, 2255, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_100 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2255, 2319, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_101 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2319, 2383, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_102 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2383, 2447, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_103 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2447, 2511, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_104 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2511, 2575, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_105 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2575, 2639, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_106 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2639, 2703, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_107 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2703, 2767, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_108 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2767, 2831, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_109 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2831, 2959, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_110 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨2959, 3087, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_111 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨3087, 3215, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_112 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨3215, 3343, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_113 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨3343, 3471, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_114 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨3471, 3599, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_115 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨3599, 3727, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_116 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨3727, 3855, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_117 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨3855, 3983, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_118 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨3983, 4111, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_119 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨4111, 4239, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_120 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨4239, 4367, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_121 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨4367, 4495, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_122 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨4495, 4751, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_123 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨4751, 5007, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_124 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨5007, 5263, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_125 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨5263, 5519, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_126 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨5519, 5775, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_127 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨11550, 11919, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_128 :
    b6p1d_00bbaa_odBoxOk 6
      ⟨11919, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 6
      48 1
      1455 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 6
      48 1
      7 1 (b6p1d_00bbaa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_59 <|
  hr
private theorem b6p1d_00bbaa_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 6
      48 1
      4239 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 6
      48 1
      1455 128 (b6p1d_00bbaa_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_119 <|
  hr
private theorem b6p1d_00bbaa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 6
      48 1
      4239 128 b6p1d_00bbaa_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od6_128 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1d_00bbaa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 6
      48 1
      7 1 b6p1d_00bbaa_od6_boxes = true :=
  b6p1d_00bbaa_od6_ok_s0 <|
  b6p1d_00bbaa_od6_ok_s1 <|
  b6p1d_00bbaa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
