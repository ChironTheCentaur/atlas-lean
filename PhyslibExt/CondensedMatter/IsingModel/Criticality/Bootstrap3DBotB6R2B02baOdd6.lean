/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02baCore

/-!
# Mixed Odd Chunk 6 for `[0.518225,0.5184]x[1.3975,1.39775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r2b_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_02ba_od6_0 :
    b6r2b_02ba_odBoxOk 6
      ⟨56, 57, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_1 :
    b6r2b_02ba_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_2 :
    b6r2b_02ba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_3 :
    b6r2b_02ba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_4 :
    b6r2b_02ba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_5 :
    b6r2b_02ba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_6 :
    b6r2b_02ba_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_7 :
    b6r2b_02ba_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_8 :
    b6r2b_02ba_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_9 :
    b6r2b_02ba_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_10 :
    b6r2b_02ba_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_11 :
    b6r2b_02ba_odBoxOk 6
      ⟨245, 246, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_12 :
    b6r2b_02ba_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_13 :
    b6r2b_02ba_odBoxOk 6
      ⟨494, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_14 :
    b6r2b_02ba_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_15 :
    b6r2b_02ba_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_16 :
    b6r2b_02ba_odBoxOk 6
      ⟨497, 498, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_17 :
    b6r2b_02ba_odBoxOk 6
      ⟨498, 499, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_18 :
    b6r2b_02ba_odBoxOk 6
      ⟨998, 999, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_19 :
    b6r2b_02ba_odBoxOk 6
      ⟨999, 1000, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_20 :
    b6r2b_02ba_odBoxOk 6
      ⟨1000, 1001, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_21 :
    b6r2b_02ba_odBoxOk 6
      ⟨1001, 1002, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_22 :
    b6r2b_02ba_odBoxOk 6
      ⟨1002, 1003, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_23 :
    b6r2b_02ba_odBoxOk 6
      ⟨1003, 1004, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_24 :
    b6r2b_02ba_odBoxOk 6
      ⟨1004, 1005, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_25 :
    b6r2b_02ba_odBoxOk 6
      ⟨1005, 1007, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_26 :
    b6r2b_02ba_odBoxOk 6
      ⟨1007, 1009, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_27 :
    b6r2b_02ba_odBoxOk 6
      ⟨1009, 1011, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_28 :
    b6r2b_02ba_odBoxOk 6
      ⟨1011, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_29 :
    b6r2b_02ba_odBoxOk 6
      ⟨1015, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_30 :
    b6r2b_02ba_odBoxOk 6
      ⟨1019, 1023, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_31 :
    b6r2b_02ba_odBoxOk 6
      ⟨1023, 1027, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_32 :
    b6r2b_02ba_odBoxOk 6
      ⟨1027, 1031, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_33 :
    b6r2b_02ba_odBoxOk 6
      ⟨1031, 1039, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_34 :
    b6r2b_02ba_odBoxOk 6
      ⟨1039, 1047, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_35 :
    b6r2b_02ba_odBoxOk 6
      ⟨1047, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_36 :
    b6r2b_02ba_odBoxOk 6
      ⟨1055, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_37 :
    b6r2b_02ba_odBoxOk 6
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_38 :
    b6r2b_02ba_odBoxOk 6
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_39 :
    b6r2b_02ba_odBoxOk 6
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_40 :
    b6r2b_02ba_odBoxOk 6
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_41 :
    b6r2b_02ba_odBoxOk 6
      ⟨1095, 1111, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_42 :
    b6r2b_02ba_odBoxOk 6
      ⟨1111, 1127, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_43 :
    b6r2b_02ba_odBoxOk 6
      ⟨1127, 1143, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_44 :
    b6r2b_02ba_odBoxOk 6
      ⟨1143, 1159, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_45 :
    b6r2b_02ba_odBoxOk 6
      ⟨1159, 1175, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_46 :
    b6r2b_02ba_odBoxOk 6
      ⟨1175, 1191, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_47 :
    b6r2b_02ba_odBoxOk 6
      ⟨1191, 1207, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_48 :
    b6r2b_02ba_odBoxOk 6
      ⟨1207, 1223, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_49 :
    b6r2b_02ba_odBoxOk 6
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_50 :
    b6r2b_02ba_odBoxOk 6
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_51 :
    b6r2b_02ba_odBoxOk 6
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_52 :
    b6r2b_02ba_odBoxOk 6
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_53 :
    b6r2b_02ba_odBoxOk 6
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_54 :
    b6r2b_02ba_odBoxOk 6
      ⟨1303, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_55 :
    b6r2b_02ba_odBoxOk 6
      ⟨1319, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_56 :
    b6r2b_02ba_odBoxOk 6
      ⟨1335, 1351, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_57 :
    b6r2b_02ba_odBoxOk 6
      ⟨1351, 1367, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_58 :
    b6r2b_02ba_odBoxOk 6
      ⟨1367, 1383, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_59 :
    b6r2b_02ba_odBoxOk 6
      ⟨1383, 1399, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_60 :
    b6r2b_02ba_odBoxOk 6
      ⟨1399, 1415, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_61 :
    b6r2b_02ba_odBoxOk 6
      ⟨1415, 1431, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_62 :
    b6r2b_02ba_odBoxOk 6
      ⟨1431, 1439, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_63 :
    b6r2b_02ba_odBoxOk 6
      ⟨1439, 1447, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_64 :
    b6r2b_02ba_odBoxOk 6
      ⟨1447, 1455, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_65 :
    b6r2b_02ba_odBoxOk 6
      ⟨1455, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_66 :
    b6r2b_02ba_odBoxOk 6
      ⟨1463, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_67 :
    b6r2b_02ba_odBoxOk 6
      ⟨1471, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_68 :
    b6r2b_02ba_odBoxOk 6
      ⟨1479, 1487, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_69 :
    b6r2b_02ba_odBoxOk 6
      ⟨1487, 1495, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_70 :
    b6r2b_02ba_odBoxOk 6
      ⟨1495, 1503, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_71 :
    b6r2b_02ba_odBoxOk 6
      ⟨1503, 1511, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_72 :
    b6r2b_02ba_odBoxOk 6
      ⟨1511, 1519, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_73 :
    b6r2b_02ba_odBoxOk 6
      ⟨1519, 1527, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_74 :
    b6r2b_02ba_odBoxOk 6
      ⟨1527, 1535, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_75 :
    b6r2b_02ba_odBoxOk 6
      ⟨1535, 1543, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_76 :
    b6r2b_02ba_odBoxOk 6
      ⟨1543, 1551, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_77 :
    b6r2b_02ba_odBoxOk 6
      ⟨1551, 1559, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_78 :
    b6r2b_02ba_odBoxOk 6
      ⟨1559, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_79 :
    b6r2b_02ba_odBoxOk 6
      ⟨1567, 1583, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_80 :
    b6r2b_02ba_odBoxOk 6
      ⟨1583, 1599, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_81 :
    b6r2b_02ba_odBoxOk 6
      ⟨1599, 1615, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_82 :
    b6r2b_02ba_odBoxOk 6
      ⟨1615, 1631, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_83 :
    b6r2b_02ba_odBoxOk 6
      ⟨1631, 1647, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_84 :
    b6r2b_02ba_odBoxOk 6
      ⟨1647, 1663, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_85 :
    b6r2b_02ba_odBoxOk 6
      ⟨1663, 1679, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_86 :
    b6r2b_02ba_odBoxOk 6
      ⟨1679, 1695, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_87 :
    b6r2b_02ba_odBoxOk 6
      ⟨1695, 1727, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_88 :
    b6r2b_02ba_odBoxOk 6
      ⟨1727, 1759, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_89 :
    b6r2b_02ba_odBoxOk 6
      ⟨1759, 1791, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_90 :
    b6r2b_02ba_odBoxOk 6
      ⟨1791, 1823, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_91 :
    b6r2b_02ba_odBoxOk 6
      ⟨1823, 1855, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_92 :
    b6r2b_02ba_odBoxOk 6
      ⟨1855, 1887, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_93 :
    b6r2b_02ba_odBoxOk 6
      ⟨1887, 1919, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_94 :
    b6r2b_02ba_odBoxOk 6
      ⟨1919, 1951, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_95 :
    b6r2b_02ba_odBoxOk 6
      ⟨1951, 2015, 128, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_96 :
    b6r2b_02ba_odBoxOk 6
      ⟨2015, 2079, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_97 :
    b6r2b_02ba_odBoxOk 6
      ⟨2079, 2143, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_98 :
    b6r2b_02ba_odBoxOk 6
      ⟨2143, 2207, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_99 :
    b6r2b_02ba_odBoxOk 6
      ⟨2207, 2271, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_100 :
    b6r2b_02ba_odBoxOk 6
      ⟨2271, 2335, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_101 :
    b6r2b_02ba_odBoxOk 6
      ⟨2335, 2399, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_102 :
    b6r2b_02ba_odBoxOk 6
      ⟨2399, 2463, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_103 :
    b6r2b_02ba_odBoxOk 6
      ⟨2463, 2527, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_104 :
    b6r2b_02ba_odBoxOk 6
      ⟨2527, 2655, 128, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_105 :
    b6r2b_02ba_odBoxOk 6
      ⟨2655, 2783, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_106 :
    b6r2b_02ba_odBoxOk 6
      ⟨2783, 2911, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_107 :
    b6r2b_02ba_odBoxOk 6
      ⟨2911, 3039, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_108 :
    b6r2b_02ba_odBoxOk 6
      ⟨3039, 3167, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_109 :
    b6r2b_02ba_odBoxOk 6
      ⟨3167, 3295, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_110 :
    b6r2b_02ba_odBoxOk 6
      ⟨3295, 3423, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_111 :
    b6r2b_02ba_odBoxOk 6
      ⟨3423, 3551, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_112 :
    b6r2b_02ba_odBoxOk 6
      ⟨3551, 3679, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_113 :
    b6r2b_02ba_odBoxOk 6
      ⟨3679, 3807, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_114 :
    b6r2b_02ba_odBoxOk 6
      ⟨3807, 4063, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_115 :
    b6r2b_02ba_odBoxOk 6
      ⟨4063, 4319, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_116 :
    b6r2b_02ba_odBoxOk 6
      ⟨4319, 4575, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_117 :
    b6r2b_02ba_odBoxOk 6
      ⟨4575, 4831, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_118 :
    b6r2b_02ba_odBoxOk 6
      ⟨4831, 5087, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_119 :
    b6r2b_02ba_odBoxOk 6
      ⟨5087, 5343, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_120 :
    b6r2b_02ba_odBoxOk 6
      ⟨5343, 5599, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_121 :
    b6r2b_02ba_odBoxOk 6
      ⟨5599, 5855, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_122 :
    b6r2b_02ba_odBoxOk 6
      ⟨5855, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 6
      48 1
      1399 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 6
      48 1
      7 1 (b6r2b_02ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_59 <|
  hr
private theorem b6r2b_02ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 6
      48 1
      5343 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 6
      48 1
      1399 128 (b6r2b_02ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_119 <|
  hr
private theorem b6r2b_02ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 6
      48 1
      5343 128 b6r2b_02ba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od6_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_02ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 6
      48 1
      7 1 b6r2b_02ba_od6_boxes = true :=
  b6r2b_02ba_od6_ok_s0 <|
  b6r2b_02ba_od6_ok_s1 <|
  b6r2b_02ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
