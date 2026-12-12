/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbabCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.3725,1.37375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b4_10bbab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbab_od6_0 :
    b4_10bbab_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_1 :
    b4_10bbab_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_2 :
    b4_10bbab_odBoxOk 6
      ⟨114, 115, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_3 :
    b4_10bbab_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_4 :
    b4_10bbab_odBoxOk 6
      ⟨231, 232, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_5 :
    b4_10bbab_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_6 :
    b4_10bbab_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_7 :
    b4_10bbab_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_8 :
    b4_10bbab_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_9 :
    b4_10bbab_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_10 :
    b4_10bbab_odBoxOk 6
      ⟨237, 238, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_11 :
    b4_10bbab_odBoxOk 6
      ⟨476, 477, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_12 :
    b4_10bbab_odBoxOk 6
      ⟨477, 478, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_13 :
    b4_10bbab_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_14 :
    b4_10bbab_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_15 :
    b4_10bbab_odBoxOk 6
      ⟨480, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_16 :
    b4_10bbab_odBoxOk 6
      ⟨481, 482, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_17 :
    b4_10bbab_odBoxOk 6
      ⟨482, 483, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_18 :
    b4_10bbab_odBoxOk 6
      ⟨966, 967, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_19 :
    b4_10bbab_odBoxOk 6
      ⟨967, 968, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_20 :
    b4_10bbab_odBoxOk 6
      ⟨968, 969, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_21 :
    b4_10bbab_odBoxOk 6
      ⟨969, 970, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_22 :
    b4_10bbab_odBoxOk 6
      ⟨970, 971, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_23 :
    b4_10bbab_odBoxOk 6
      ⟨971, 972, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_24 :
    b4_10bbab_odBoxOk 6
      ⟨972, 973, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_25 :
    b4_10bbab_odBoxOk 6
      ⟨973, 974, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_26 :
    b4_10bbab_odBoxOk 6
      ⟨974, 975, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_27 :
    b4_10bbab_odBoxOk 6
      ⟨975, 977, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_28 :
    b4_10bbab_odBoxOk 6
      ⟨977, 979, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_29 :
    b4_10bbab_odBoxOk 6
      ⟨979, 981, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_30 :
    b4_10bbab_odBoxOk 6
      ⟨981, 983, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_31 :
    b4_10bbab_odBoxOk 6
      ⟨983, 985, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_32 :
    b4_10bbab_odBoxOk 6
      ⟨985, 987, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_33 :
    b4_10bbab_odBoxOk 6
      ⟨987, 989, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_34 :
    b4_10bbab_odBoxOk 6
      ⟨989, 991, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_35 :
    b4_10bbab_odBoxOk 6
      ⟨991, 995, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_36 :
    b4_10bbab_odBoxOk 6
      ⟨995, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_37 :
    b4_10bbab_odBoxOk 6
      ⟨999, 1003, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_38 :
    b4_10bbab_odBoxOk 6
      ⟨1003, 1007, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_39 :
    b4_10bbab_odBoxOk 6
      ⟨1007, 1011, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_40 :
    b4_10bbab_odBoxOk 6
      ⟨1011, 1015, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_41 :
    b4_10bbab_odBoxOk 6
      ⟨1015, 1019, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_42 :
    b4_10bbab_odBoxOk 6
      ⟨1019, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_43 :
    b4_10bbab_odBoxOk 6
      ⟨1023, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_44 :
    b4_10bbab_odBoxOk 6
      ⟨1027, 1031, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_45 :
    b4_10bbab_odBoxOk 6
      ⟨1031, 1039, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_46 :
    b4_10bbab_odBoxOk 6
      ⟨1039, 1047, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_47 :
    b4_10bbab_odBoxOk 6
      ⟨1047, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_48 :
    b4_10bbab_odBoxOk 6
      ⟨1055, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_49 :
    b4_10bbab_odBoxOk 6
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_50 :
    b4_10bbab_odBoxOk 6
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_51 :
    b4_10bbab_odBoxOk 6
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_52 :
    b4_10bbab_odBoxOk 6
      ⟨1087, 1095, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_53 :
    b4_10bbab_odBoxOk 6
      ⟨1095, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_54 :
    b4_10bbab_odBoxOk 6
      ⟨1103, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_55 :
    b4_10bbab_odBoxOk 6
      ⟨1111, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_56 :
    b4_10bbab_odBoxOk 6
      ⟨1119, 1127, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_57 :
    b4_10bbab_odBoxOk 6
      ⟨1127, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_58 :
    b4_10bbab_odBoxOk 6
      ⟨1135, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_59 :
    b4_10bbab_odBoxOk 6
      ⟨1143, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_60 :
    b4_10bbab_odBoxOk 6
      ⟨1151, 1159, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_61 :
    b4_10bbab_odBoxOk 6
      ⟨1159, 1167, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_62 :
    b4_10bbab_odBoxOk 6
      ⟨1167, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_63 :
    b4_10bbab_odBoxOk 6
      ⟨1175, 1191, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_64 :
    b4_10bbab_odBoxOk 6
      ⟨1191, 1207, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_65 :
    b4_10bbab_odBoxOk 6
      ⟨1207, 1223, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_66 :
    b4_10bbab_odBoxOk 6
      ⟨1223, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_67 :
    b4_10bbab_odBoxOk 6
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_68 :
    b4_10bbab_odBoxOk 6
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_69 :
    b4_10bbab_odBoxOk 6
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_70 :
    b4_10bbab_odBoxOk 6
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_71 :
    b4_10bbab_odBoxOk 6
      ⟨1303, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_72 :
    b4_10bbab_odBoxOk 6
      ⟨1319, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_73 :
    b4_10bbab_odBoxOk 6
      ⟨1335, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_74 :
    b4_10bbab_odBoxOk 6
      ⟨1351, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_75 :
    b4_10bbab_odBoxOk 6
      ⟨1367, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_76 :
    b4_10bbab_odBoxOk 6
      ⟨1383, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_77 :
    b4_10bbab_odBoxOk 6
      ⟨1399, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_78 :
    b4_10bbab_odBoxOk 6
      ⟨1415, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_79 :
    b4_10bbab_odBoxOk 6
      ⟨1431, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_80 :
    b4_10bbab_odBoxOk 6
      ⟨1447, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_81 :
    b4_10bbab_odBoxOk 6
      ⟨1463, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_82 :
    b4_10bbab_odBoxOk 6
      ⟨1479, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_83 :
    b4_10bbab_odBoxOk 6
      ⟨1495, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_84 :
    b4_10bbab_odBoxOk 6
      ⟨1511, 1527, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_85 :
    b4_10bbab_odBoxOk 6
      ⟨1527, 1543, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_86 :
    b4_10bbab_odBoxOk 6
      ⟨1543, 1559, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_87 :
    b4_10bbab_odBoxOk 6
      ⟨1559, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_88 :
    b4_10bbab_odBoxOk 6
      ⟨1575, 1591, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_89 :
    b4_10bbab_odBoxOk 6
      ⟨1591, 1607, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_90 :
    b4_10bbab_odBoxOk 6
      ⟨1607, 1623, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_91 :
    b4_10bbab_odBoxOk 6
      ⟨1623, 1639, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_92 :
    b4_10bbab_odBoxOk 6
      ⟨1639, 1655, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_93 :
    b4_10bbab_odBoxOk 6
      ⟨1655, 1671, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_94 :
    b4_10bbab_odBoxOk 6
      ⟨1671, 1687, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_95 :
    b4_10bbab_odBoxOk 6
      ⟨1687, 1703, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_96 :
    b4_10bbab_odBoxOk 6
      ⟨1703, 1719, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_97 :
    b4_10bbab_odBoxOk 6
      ⟨1719, 1735, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_98 :
    b4_10bbab_odBoxOk 6
      ⟨1735, 1751, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_99 :
    b4_10bbab_odBoxOk 6
      ⟨1751, 1783, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_100 :
    b4_10bbab_odBoxOk 6
      ⟨1783, 1815, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_101 :
    b4_10bbab_odBoxOk 6
      ⟨1815, 1847, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_102 :
    b4_10bbab_odBoxOk 6
      ⟨1847, 1879, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_103 :
    b4_10bbab_odBoxOk 6
      ⟨1879, 1911, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_104 :
    b4_10bbab_odBoxOk 6
      ⟨1911, 1943, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_105 :
    b4_10bbab_odBoxOk 6
      ⟨1943, 1975, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_106 :
    b4_10bbab_odBoxOk 6
      ⟨1975, 2007, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_107 :
    b4_10bbab_odBoxOk 6
      ⟨2007, 2039, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_108 :
    b4_10bbab_odBoxOk 6
      ⟨2039, 2071, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_109 :
    b4_10bbab_odBoxOk 6
      ⟨2071, 2103, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_110 :
    b4_10bbab_odBoxOk 6
      ⟨2103, 2135, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_111 :
    b4_10bbab_odBoxOk 6
      ⟨2135, 2167, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_112 :
    b4_10bbab_odBoxOk 6
      ⟨2167, 2199, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_113 :
    b4_10bbab_odBoxOk 6
      ⟨2199, 2231, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_114 :
    b4_10bbab_odBoxOk 6
      ⟨2231, 2263, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_115 :
    b4_10bbab_odBoxOk 6
      ⟨2263, 2295, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_116 :
    b4_10bbab_odBoxOk 6
      ⟨2295, 2359, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_117 :
    b4_10bbab_odBoxOk 6
      ⟨2359, 2423, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_118 :
    b4_10bbab_odBoxOk 6
      ⟨2423, 2487, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_119 :
    b4_10bbab_odBoxOk 6
      ⟨2487, 2551, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_120 :
    b4_10bbab_odBoxOk 6
      ⟨2551, 2615, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_121 :
    b4_10bbab_odBoxOk 6
      ⟨2615, 2679, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_122 :
    b4_10bbab_odBoxOk 6
      ⟨2679, 2743, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_123 :
    b4_10bbab_odBoxOk 6
      ⟨2743, 2807, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_124 :
    b4_10bbab_odBoxOk 6
      ⟨2807, 2871, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_125 :
    b4_10bbab_odBoxOk 6
      ⟨2871, 2935, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_126 :
    b4_10bbab_odBoxOk 6
      ⟨2935, 2999, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_127 :
    b4_10bbab_odBoxOk 6
      ⟨2999, 3063, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_128 :
    b4_10bbab_odBoxOk 6
      ⟨3063, 3127, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_129 :
    b4_10bbab_odBoxOk 6
      ⟨3127, 3191, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_130 :
    b4_10bbab_odBoxOk 6
      ⟨3191, 3255, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_131 :
    b4_10bbab_odBoxOk 6
      ⟨3255, 3383, 128, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_132 :
    b4_10bbab_odBoxOk 6
      ⟨3383, 3511, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_133 :
    b4_10bbab_odBoxOk 6
      ⟨3511, 3639, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_134 :
    b4_10bbab_odBoxOk 6
      ⟨3639, 3767, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_135 :
    b4_10bbab_odBoxOk 6
      ⟨3767, 3895, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_136 :
    b4_10bbab_odBoxOk 6
      ⟨3895, 4023, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_137 :
    b4_10bbab_odBoxOk 6
      ⟨4023, 4151, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_138 :
    b4_10bbab_odBoxOk 6
      ⟨4151, 4279, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_139 :
    b4_10bbab_odBoxOk 6
      ⟨4279, 4407, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_140 :
    b4_10bbab_odBoxOk 6
      ⟨4407, 4535, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_141 :
    b4_10bbab_odBoxOk 6
      ⟨4535, 4663, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_142 :
    b4_10bbab_odBoxOk 6
      ⟨4663, 4791, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_143 :
    b4_10bbab_odBoxOk 6
      ⟨4791, 4919, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_144 :
    b4_10bbab_odBoxOk 6
      ⟨4919, 5047, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_145 :
    b4_10bbab_odBoxOk 6
      ⟨5047, 5303, 128, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_146 :
    b4_10bbab_odBoxOk 6
      ⟨5303, 5559, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_147 :
    b4_10bbab_odBoxOk 6
      ⟨5559, 5815, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_148 :
    b4_10bbab_odBoxOk 6
      ⟨11630, 11959, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_149 :
    b4_10bbab_odBoxOk 6
      ⟨11959, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbab_pPos b4_10bbab_pNeg b4_10bbab_pPosCol b4_10bbab_pNegCol
      10361 10368 27450 27475 20000 6
      48 1
      1151 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbab_pPos b4_10bbab_pNeg b4_10bbab_pPosCol b4_10bbab_pNegCol
      10361 10368 27450 27475 20000 6
      48 1
      7 1 (b4_10bbab_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_59 <|
  hr
private theorem b4_10bbab_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbab_pPos b4_10bbab_pNeg b4_10bbab_pPosCol b4_10bbab_pNegCol
      10361 10368 27450 27475 20000 6
      48 1
      2551 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbab_pPos b4_10bbab_pNeg b4_10bbab_pPosCol b4_10bbab_pNegCol
      10361 10368 27450 27475 20000 6
      48 1
      1151 128 (b4_10bbab_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_119 <|
  hr
private theorem b4_10bbab_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbab_pPos b4_10bbab_pNeg b4_10bbab_pPosCol b4_10bbab_pNegCol
      10361 10368 27450 27475 20000 6
      48 1
      2551 128 b4_10bbab_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od6_149 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbab_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbab_pPos b4_10bbab_pNeg b4_10bbab_pPosCol b4_10bbab_pNegCol
      10361 10368 27450 27475 20000 6
      48 1
      7 1 b4_10bbab_od6_boxes = true :=
  b4_10bbab_od6_ok_s0 <|
  b4_10bbab_od6_ok_s1 <|
  b4_10bbab_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
