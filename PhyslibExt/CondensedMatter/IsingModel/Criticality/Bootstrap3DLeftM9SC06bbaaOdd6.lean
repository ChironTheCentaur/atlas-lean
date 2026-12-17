/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06bbaaCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.516875]x[1.377,1.37725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9sc_06bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06bbaa_od6_0 :
    m9sc_06bbaa_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_1 :
    m9sc_06bbaa_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_2 :
    m9sc_06bbaa_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_3 :
    m9sc_06bbaa_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_4 :
    m9sc_06bbaa_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_5 :
    m9sc_06bbaa_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_6 :
    m9sc_06bbaa_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_7 :
    m9sc_06bbaa_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_8 :
    m9sc_06bbaa_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_9 :
    m9sc_06bbaa_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_10 :
    m9sc_06bbaa_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_11 :
    m9sc_06bbaa_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_12 :
    m9sc_06bbaa_odBoxOk 6
      ⟨244, 245, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_13 :
    m9sc_06bbaa_odBoxOk 6
      ⟨490, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_14 :
    m9sc_06bbaa_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_15 :
    m9sc_06bbaa_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_16 :
    m9sc_06bbaa_odBoxOk 6
      ⟨493, 494, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_17 :
    m9sc_06bbaa_odBoxOk 6
      ⟨494, 495, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_18 :
    m9sc_06bbaa_odBoxOk 6
      ⟨990, 991, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_19 :
    m9sc_06bbaa_odBoxOk 6
      ⟨991, 992, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_20 :
    m9sc_06bbaa_odBoxOk 6
      ⟨992, 993, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_21 :
    m9sc_06bbaa_odBoxOk 6
      ⟨993, 994, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_22 :
    m9sc_06bbaa_odBoxOk 6
      ⟨994, 995, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_23 :
    m9sc_06bbaa_odBoxOk 6
      ⟨995, 996, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_24 :
    m9sc_06bbaa_odBoxOk 6
      ⟨996, 997, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_25 :
    m9sc_06bbaa_odBoxOk 6
      ⟨997, 999, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_26 :
    m9sc_06bbaa_odBoxOk 6
      ⟨999, 1001, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_27 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1001, 1003, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_28 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1003, 1005, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_29 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1005, 1007, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_30 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1007, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_31 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1011, 1015, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_32 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1015, 1019, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_33 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1019, 1023, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_34 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1023, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_35 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1027, 1031, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_36 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1031, 1039, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_37 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1039, 1047, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_38 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1047, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_39 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1055, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_40 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_41 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_42 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_43 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_44 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1095, 1103, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_45 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1103, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_46 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1111, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_47 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1119, 1135, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_48 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1135, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_49 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1151, 1167, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_50 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1167, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_51 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1183, 1199, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_52 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1199, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_53 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1215, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_54 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1231, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_55 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1247, 1263, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_56 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1263, 1279, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_57 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1279, 1295, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_58 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1295, 1311, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_59 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1311, 1327, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_60 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1327, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_61 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1343, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_62 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1359, 1375, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_63 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1375, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_64 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1383, 1391, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_65 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1391, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_66 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1399, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_67 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1407, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_68 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1415, 1423, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_69 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1423, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_70 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1431, 1439, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_71 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1439, 1447, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_72 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1447, 1455, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_73 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1455, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_74 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1463, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_75 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1471, 1479, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_76 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1479, 1487, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_77 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1487, 1495, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_78 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1495, 1503, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_79 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1503, 1511, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_80 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1511, 1519, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_81 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1519, 1527, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_82 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1527, 1535, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_83 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1535, 1543, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_84 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1543, 1551, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_85 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1551, 1559, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_86 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1559, 1567, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_87 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1567, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_88 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1575, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_89 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1583, 1591, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_90 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1591, 1599, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_91 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1599, 1607, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_92 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1607, 1623, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_93 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1623, 1639, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_94 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1639, 1655, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_95 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1655, 1671, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_96 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1671, 1687, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_97 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1687, 1703, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_98 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1703, 1719, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_99 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1719, 1735, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_100 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1735, 1751, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_101 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1751, 1767, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_102 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1767, 1799, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_103 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1799, 1831, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_104 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1831, 1863, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_105 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1863, 1895, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_106 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1895, 1927, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_107 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1927, 1959, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_108 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1959, 1991, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_109 :
    m9sc_06bbaa_odBoxOk 6
      ⟨1991, 2023, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_110 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2023, 2055, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_111 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2055, 2087, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_112 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2087, 2119, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_113 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2119, 2151, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_114 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2151, 2215, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_115 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2215, 2279, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_116 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2279, 2343, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_117 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2343, 2407, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_118 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2407, 2471, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_119 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2471, 2535, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_120 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2535, 2599, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_121 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2599, 2663, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_122 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2663, 2727, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_123 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2727, 2791, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_124 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2791, 2855, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_125 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2855, 2919, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_126 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2919, 2983, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_127 :
    m9sc_06bbaa_odBoxOk 6
      ⟨2983, 3111, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_128 :
    m9sc_06bbaa_odBoxOk 6
      ⟨3111, 3239, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_129 :
    m9sc_06bbaa_odBoxOk 6
      ⟨3239, 3367, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_130 :
    m9sc_06bbaa_odBoxOk 6
      ⟨3367, 3495, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_131 :
    m9sc_06bbaa_odBoxOk 6
      ⟨3495, 3623, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_132 :
    m9sc_06bbaa_odBoxOk 6
      ⟨3623, 3751, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_133 :
    m9sc_06bbaa_odBoxOk 6
      ⟨3751, 3879, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_134 :
    m9sc_06bbaa_odBoxOk 6
      ⟨3879, 4007, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_135 :
    m9sc_06bbaa_odBoxOk 6
      ⟨4007, 4135, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_136 :
    m9sc_06bbaa_odBoxOk 6
      ⟨4135, 4263, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_137 :
    m9sc_06bbaa_odBoxOk 6
      ⟨4263, 4391, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_138 :
    m9sc_06bbaa_odBoxOk 6
      ⟨4391, 4519, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_139 :
    m9sc_06bbaa_odBoxOk 6
      ⟨4519, 4647, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_140 :
    m9sc_06bbaa_odBoxOk 6
      ⟨4647, 4903, 128, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_141 :
    m9sc_06bbaa_odBoxOk 6
      ⟨4903, 5159, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_142 :
    m9sc_06bbaa_odBoxOk 6
      ⟨5159, 5415, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_143 :
    m9sc_06bbaa_odBoxOk 6
      ⟨5415, 5671, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_144 :
    m9sc_06bbaa_odBoxOk 6
      ⟨11342, 11815, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_145 :
    m9sc_06bbaa_odBoxOk 6
      ⟨11815, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 6
      48 1
      1327 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 6
      48 1
      7 1 (m9sc_06bbaa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_59 <|
  hr
private theorem m9sc_06bbaa_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 6
      48 1
      2535 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 6
      48 1
      1327 128 (m9sc_06bbaa_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_119 <|
  hr
private theorem m9sc_06bbaa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 6
      48 1
      2535 128 m9sc_06bbaa_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od6_145 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_06bbaa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 6
      48 1
      7 1 m9sc_06bbaa_od6_boxes = true :=
  m9sc_06bbaa_od6_ok_s0 <|
  m9sc_06bbaa_od6_ok_s1 <|
  m9sc_06bbaa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
