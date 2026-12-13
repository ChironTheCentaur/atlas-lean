/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103abbCore

/-!
# Mixed Odd Chunk 6 for `[0.514625,0.515]x[1.365375,1.36575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7hr1_03abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03abb_od6_0 :
    m7hr1_03abb_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_1 :
    m7hr1_03abb_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_2 :
    m7hr1_03abb_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_3 :
    m7hr1_03abb_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_4 :
    m7hr1_03abb_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_5 :
    m7hr1_03abb_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_6 :
    m7hr1_03abb_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_7 :
    m7hr1_03abb_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_8 :
    m7hr1_03abb_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_9 :
    m7hr1_03abb_odBoxOk 6
      ⟨243, 244, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_10 :
    m7hr1_03abb_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_11 :
    m7hr1_03abb_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_12 :
    m7hr1_03abb_odBoxOk 6
      ⟨490, 491, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_13 :
    m7hr1_03abb_odBoxOk 6
      ⟨982, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_14 :
    m7hr1_03abb_odBoxOk 6
      ⟨983, 984, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_15 :
    m7hr1_03abb_odBoxOk 6
      ⟨984, 985, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_16 :
    m7hr1_03abb_odBoxOk 6
      ⟨985, 986, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_17 :
    m7hr1_03abb_odBoxOk 6
      ⟨986, 987, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_18 :
    m7hr1_03abb_odBoxOk 6
      ⟨987, 988, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_19 :
    m7hr1_03abb_odBoxOk 6
      ⟨988, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_20 :
    m7hr1_03abb_odBoxOk 6
      ⟨989, 991, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_21 :
    m7hr1_03abb_odBoxOk 6
      ⟨991, 993, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_22 :
    m7hr1_03abb_odBoxOk 6
      ⟨993, 995, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_23 :
    m7hr1_03abb_odBoxOk 6
      ⟨995, 999, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_24 :
    m7hr1_03abb_odBoxOk 6
      ⟨999, 1003, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_25 :
    m7hr1_03abb_odBoxOk 6
      ⟨1003, 1007, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_26 :
    m7hr1_03abb_odBoxOk 6
      ⟨1007, 1011, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_27 :
    m7hr1_03abb_odBoxOk 6
      ⟨1011, 1015, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_28 :
    m7hr1_03abb_odBoxOk 6
      ⟨1015, 1023, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_29 :
    m7hr1_03abb_odBoxOk 6
      ⟨1023, 1031, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_30 :
    m7hr1_03abb_odBoxOk 6
      ⟨1031, 1039, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_31 :
    m7hr1_03abb_odBoxOk 6
      ⟨1039, 1047, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_32 :
    m7hr1_03abb_odBoxOk 6
      ⟨1047, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_33 :
    m7hr1_03abb_odBoxOk 6
      ⟨1055, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_34 :
    m7hr1_03abb_odBoxOk 6
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_35 :
    m7hr1_03abb_odBoxOk 6
      ⟨1071, 1087, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_36 :
    m7hr1_03abb_odBoxOk 6
      ⟨1087, 1103, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_37 :
    m7hr1_03abb_odBoxOk 6
      ⟨1103, 1119, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_38 :
    m7hr1_03abb_odBoxOk 6
      ⟨1119, 1135, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_39 :
    m7hr1_03abb_odBoxOk 6
      ⟨1135, 1151, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_40 :
    m7hr1_03abb_odBoxOk 6
      ⟨1151, 1167, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_41 :
    m7hr1_03abb_odBoxOk 6
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_42 :
    m7hr1_03abb_odBoxOk 6
      ⟨1183, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_43 :
    m7hr1_03abb_odBoxOk 6
      ⟨1199, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_44 :
    m7hr1_03abb_odBoxOk 6
      ⟨1215, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_45 :
    m7hr1_03abb_odBoxOk 6
      ⟨1231, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_46 :
    m7hr1_03abb_odBoxOk 6
      ⟨1247, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_47 :
    m7hr1_03abb_odBoxOk 6
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_48 :
    m7hr1_03abb_odBoxOk 6
      ⟨1279, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_49 :
    m7hr1_03abb_odBoxOk 6
      ⟨1295, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_50 :
    m7hr1_03abb_odBoxOk 6
      ⟨1311, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_51 :
    m7hr1_03abb_odBoxOk 6
      ⟨1327, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_52 :
    m7hr1_03abb_odBoxOk 6
      ⟨1343, 1359, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_53 :
    m7hr1_03abb_odBoxOk 6
      ⟨1359, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_54 :
    m7hr1_03abb_odBoxOk 6
      ⟨1375, 1391, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_55 :
    m7hr1_03abb_odBoxOk 6
      ⟨1391, 1407, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_56 :
    m7hr1_03abb_odBoxOk 6
      ⟨1407, 1423, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_57 :
    m7hr1_03abb_odBoxOk 6
      ⟨1423, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_58 :
    m7hr1_03abb_odBoxOk 6
      ⟨1431, 1439, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_59 :
    m7hr1_03abb_odBoxOk 6
      ⟨1439, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_60 :
    m7hr1_03abb_odBoxOk 6
      ⟨1447, 1455, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_61 :
    m7hr1_03abb_odBoxOk 6
      ⟨1455, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_62 :
    m7hr1_03abb_odBoxOk 6
      ⟨1463, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_63 :
    m7hr1_03abb_odBoxOk 6
      ⟨1471, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_64 :
    m7hr1_03abb_odBoxOk 6
      ⟨1479, 1487, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_65 :
    m7hr1_03abb_odBoxOk 6
      ⟨1487, 1495, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_66 :
    m7hr1_03abb_odBoxOk 6
      ⟨1495, 1503, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_67 :
    m7hr1_03abb_odBoxOk 6
      ⟨1503, 1511, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_68 :
    m7hr1_03abb_odBoxOk 6
      ⟨1511, 1519, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_69 :
    m7hr1_03abb_odBoxOk 6
      ⟨1519, 1527, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_70 :
    m7hr1_03abb_odBoxOk 6
      ⟨1527, 1535, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_71 :
    m7hr1_03abb_odBoxOk 6
      ⟨1535, 1543, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_72 :
    m7hr1_03abb_odBoxOk 6
      ⟨1543, 1551, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_73 :
    m7hr1_03abb_odBoxOk 6
      ⟨1551, 1559, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_74 :
    m7hr1_03abb_odBoxOk 6
      ⟨1559, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_75 :
    m7hr1_03abb_odBoxOk 6
      ⟨1567, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_76 :
    m7hr1_03abb_odBoxOk 6
      ⟨1575, 1591, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_77 :
    m7hr1_03abb_odBoxOk 6
      ⟨1591, 1607, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_78 :
    m7hr1_03abb_odBoxOk 6
      ⟨1607, 1623, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_79 :
    m7hr1_03abb_odBoxOk 6
      ⟨1623, 1639, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_80 :
    m7hr1_03abb_odBoxOk 6
      ⟨1639, 1655, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_81 :
    m7hr1_03abb_odBoxOk 6
      ⟨1655, 1671, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_82 :
    m7hr1_03abb_odBoxOk 6
      ⟨1671, 1687, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_83 :
    m7hr1_03abb_odBoxOk 6
      ⟨1687, 1703, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_84 :
    m7hr1_03abb_odBoxOk 6
      ⟨1703, 1735, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_85 :
    m7hr1_03abb_odBoxOk 6
      ⟨1735, 1767, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_86 :
    m7hr1_03abb_odBoxOk 6
      ⟨1767, 1799, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_87 :
    m7hr1_03abb_odBoxOk 6
      ⟨1799, 1831, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_88 :
    m7hr1_03abb_odBoxOk 6
      ⟨1831, 1863, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_89 :
    m7hr1_03abb_odBoxOk 6
      ⟨1863, 1895, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_90 :
    m7hr1_03abb_odBoxOk 6
      ⟨1895, 1927, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_91 :
    m7hr1_03abb_odBoxOk 6
      ⟨1927, 1959, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_92 :
    m7hr1_03abb_odBoxOk 6
      ⟨1959, 1991, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_93 :
    m7hr1_03abb_odBoxOk 6
      ⟨1991, 2055, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_94 :
    m7hr1_03abb_odBoxOk 6
      ⟨2055, 2119, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_95 :
    m7hr1_03abb_odBoxOk 6
      ⟨2119, 2183, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_96 :
    m7hr1_03abb_odBoxOk 6
      ⟨2183, 2247, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_97 :
    m7hr1_03abb_odBoxOk 6
      ⟨2247, 2311, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_98 :
    m7hr1_03abb_odBoxOk 6
      ⟨2311, 2375, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_99 :
    m7hr1_03abb_odBoxOk 6
      ⟨2375, 2439, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_100 :
    m7hr1_03abb_odBoxOk 6
      ⟨2439, 2503, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_101 :
    m7hr1_03abb_odBoxOk 6
      ⟨2503, 2567, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_102 :
    m7hr1_03abb_odBoxOk 6
      ⟨2567, 2695, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_103 :
    m7hr1_03abb_odBoxOk 6
      ⟨2695, 2823, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_104 :
    m7hr1_03abb_odBoxOk 6
      ⟨2823, 2951, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_105 :
    m7hr1_03abb_odBoxOk 6
      ⟨2951, 3079, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_106 :
    m7hr1_03abb_odBoxOk 6
      ⟨3079, 3207, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_107 :
    m7hr1_03abb_odBoxOk 6
      ⟨3207, 3335, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_108 :
    m7hr1_03abb_odBoxOk 6
      ⟨3335, 3463, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_109 :
    m7hr1_03abb_odBoxOk 6
      ⟨3463, 3591, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_110 :
    m7hr1_03abb_odBoxOk 6
      ⟨3591, 3719, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_111 :
    m7hr1_03abb_odBoxOk 6
      ⟨3719, 3975, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_112 :
    m7hr1_03abb_odBoxOk 6
      ⟨3975, 4231, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_113 :
    m7hr1_03abb_odBoxOk 6
      ⟨4231, 4487, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_114 :
    m7hr1_03abb_odBoxOk 6
      ⟨4487, 4743, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_115 :
    m7hr1_03abb_odBoxOk 6
      ⟨4743, 4999, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_116 :
    m7hr1_03abb_odBoxOk 6
      ⟨4999, 5255, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_117 :
    m7hr1_03abb_odBoxOk 6
      ⟨5255, 5511, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_118 :
    m7hr1_03abb_odBoxOk 6
      ⟨5511, 5767, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_119 :
    m7hr1_03abb_odBoxOk 6
      ⟨5767, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 6
      48 1
      1447 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 6
      48 1
      7 1 (m7hr1_03abb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_59 <|
  hr
private theorem m7hr1_03abb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 6
      48 1
      1447 128 m7hr1_03abb_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od6_119 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_03abb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 6
      48 1
      7 1 m7hr1_03abb_od6_boxes = true :=
  m7hr1_03abb_od6_ok_s0 <|
  m7hr1_03abb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
