/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP061Core

/-!
# Parent Odd Continuum Chunk 6 for `[5177/10000,324/625]x[6999/5000,13999/10000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp061_od6_s0_0 :
    pcp061_odBoxOk 6
      ⟨56, 57, 8, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_1 :
    pcp061_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_2 :
    pcp061_odBoxOk 6
      ⟨58, 59, 8, 41, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_3 :
    pcp061_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_4 :
    pcp061_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_5 :
    pcp061_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_6 :
    pcp061_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_7 :
    pcp061_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_8 :
    pcp061_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_9 :
    pcp061_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_10 :
    pcp061_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_11 :
    pcp061_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_12 :
    pcp061_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_13 :
    pcp061_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_14 :
    pcp061_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_15 :
    pcp061_odBoxOk 6
      ⟨499, 500, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_16 :
    pcp061_odBoxOk 6
      ⟨500, 501, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_17 :
    pcp061_odBoxOk 6
      ⟨1002, 1003, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_18 :
    pcp061_odBoxOk 6
      ⟨1003, 1004, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_19 :
    pcp061_odBoxOk 6
      ⟨1004, 1005, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_20 :
    pcp061_odBoxOk 6
      ⟨1005, 1006, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_21 :
    pcp061_odBoxOk 6
      ⟨1006, 1007, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_22 :
    pcp061_odBoxOk 6
      ⟨1007, 1009, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_23 :
    pcp061_odBoxOk 6
      ⟨1009, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_24 :
    pcp061_odBoxOk 6
      ⟨1011, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_25 :
    pcp061_odBoxOk 6
      ⟨1013, 1015, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_26 :
    pcp061_odBoxOk 6
      ⟨1015, 1019, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_27 :
    pcp061_odBoxOk 6
      ⟨1019, 1023, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_28 :
    pcp061_odBoxOk 6
      ⟨1023, 1027, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_29 :
    pcp061_odBoxOk 6
      ⟨1027, 1031, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_30 :
    pcp061_odBoxOk 6
      ⟨1031, 1039, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_31 :
    pcp061_odBoxOk 6
      ⟨1039, 1047, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_32 :
    pcp061_odBoxOk 6
      ⟨1047, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_33 :
    pcp061_odBoxOk 6
      ⟨1055, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_34 :
    pcp061_odBoxOk 6
      ⟨1063, 1071, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_35 :
    pcp061_odBoxOk 6
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_36 :
    pcp061_odBoxOk 6
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_37 :
    pcp061_odBoxOk 6
      ⟨1087, 1103, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_38 :
    pcp061_odBoxOk 6
      ⟨1103, 1119, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_39 :
    pcp061_odBoxOk 6
      ⟨1119, 1135, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_40 :
    pcp061_odBoxOk 6
      ⟨1135, 1151, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_41 :
    pcp061_odBoxOk 6
      ⟨1151, 1167, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_42 :
    pcp061_odBoxOk 6
      ⟨1167, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_43 :
    pcp061_odBoxOk 6
      ⟨1183, 1199, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_44 :
    pcp061_odBoxOk 6
      ⟨1199, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_45 :
    pcp061_odBoxOk 6
      ⟨1215, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_46 :
    pcp061_odBoxOk 6
      ⟨1231, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_47 :
    pcp061_odBoxOk 6
      ⟨1247, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_48 :
    pcp061_odBoxOk 6
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_49 :
    pcp061_odBoxOk 6
      ⟨1279, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_50 :
    pcp061_odBoxOk 6
      ⟨1295, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_51 :
    pcp061_odBoxOk 6
      ⟨1311, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_52 :
    pcp061_odBoxOk 6
      ⟨1327, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_53 :
    pcp061_odBoxOk 6
      ⟨1343, 1359, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_54 :
    pcp061_odBoxOk 6
      ⟨1359, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_55 :
    pcp061_odBoxOk 6
      ⟨1375, 1391, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_56 :
    pcp061_odBoxOk 6
      ⟨1391, 1407, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_57 :
    pcp061_odBoxOk 6
      ⟨1407, 1423, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_58 :
    pcp061_odBoxOk 6
      ⟨1423, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_59 :
    pcp061_odBoxOk 6
      ⟨1431, 1439, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_60 :
    pcp061_odBoxOk 6
      ⟨1439, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_61 :
    pcp061_odBoxOk 6
      ⟨1447, 1455, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_62 :
    pcp061_odBoxOk 6
      ⟨1455, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_63 :
    pcp061_odBoxOk 6
      ⟨1463, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_64 :
    pcp061_odBoxOk 6
      ⟨1471, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_65 :
    pcp061_odBoxOk 6
      ⟨1479, 1487, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_66 :
    pcp061_odBoxOk 6
      ⟨1487, 1495, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_67 :
    pcp061_odBoxOk 6
      ⟨1495, 1503, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_68 :
    pcp061_odBoxOk 6
      ⟨1503, 1511, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_69 :
    pcp061_odBoxOk 6
      ⟨1511, 1519, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_70 :
    pcp061_odBoxOk 6
      ⟨1519, 1527, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_71 :
    pcp061_odBoxOk 6
      ⟨1527, 1535, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_72 :
    pcp061_odBoxOk 6
      ⟨1535, 1543, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_73 :
    pcp061_odBoxOk 6
      ⟨1543, 1551, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_74 :
    pcp061_odBoxOk 6
      ⟨1551, 1559, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_75 :
    pcp061_odBoxOk 6
      ⟨1559, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_76 :
    pcp061_odBoxOk 6
      ⟨1567, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_77 :
    pcp061_odBoxOk 6
      ⟨1575, 1591, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_78 :
    pcp061_odBoxOk 6
      ⟨1591, 1607, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_79 :
    pcp061_odBoxOk 6
      ⟨1607, 1623, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_80 :
    pcp061_odBoxOk 6
      ⟨1623, 1639, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_81 :
    pcp061_odBoxOk 6
      ⟨1639, 1655, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_82 :
    pcp061_odBoxOk 6
      ⟨1655, 1671, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_83 :
    pcp061_odBoxOk 6
      ⟨1671, 1687, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_84 :
    pcp061_odBoxOk 6
      ⟨1687, 1703, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_85 :
    pcp061_odBoxOk 6
      ⟨1703, 1719, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_86 :
    pcp061_odBoxOk 6
      ⟨1719, 1751, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_87 :
    pcp061_odBoxOk 6
      ⟨1751, 1783, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_88 :
    pcp061_odBoxOk 6
      ⟨1783, 1815, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_89 :
    pcp061_odBoxOk 6
      ⟨1815, 1847, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_90 :
    pcp061_odBoxOk 6
      ⟨1847, 1879, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_91 :
    pcp061_odBoxOk 6
      ⟨1879, 1911, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_92 :
    pcp061_odBoxOk 6
      ⟨1911, 1943, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_93 :
    pcp061_odBoxOk 6
      ⟨1943, 1975, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_94 :
    pcp061_odBoxOk 6
      ⟨1975, 2007, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_95 :
    pcp061_odBoxOk 6
      ⟨2007, 2071, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_96 :
    pcp061_odBoxOk 6
      ⟨2071, 2135, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_97 :
    pcp061_odBoxOk 6
      ⟨2135, 2199, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_98 :
    pcp061_odBoxOk 6
      ⟨2199, 2263, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_99 :
    pcp061_odBoxOk 6
      ⟨2263, 2327, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_100 :
    pcp061_odBoxOk 6
      ⟨2327, 2391, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_101 :
    pcp061_odBoxOk 6
      ⟨2391, 2455, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_102 :
    pcp061_odBoxOk 6
      ⟨2455, 2519, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_103 :
    pcp061_odBoxOk 6
      ⟨2519, 2583, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_104 :
    pcp061_odBoxOk 6
      ⟨2583, 2647, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_105 :
    pcp061_odBoxOk 6
      ⟨2647, 2711, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_106 :
    pcp061_odBoxOk 6
      ⟨2711, 2839, 128, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_107 :
    pcp061_odBoxOk 6
      ⟨2839, 2967, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_108 :
    pcp061_odBoxOk 6
      ⟨2967, 3095, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_109 :
    pcp061_odBoxOk 6
      ⟨3095, 3223, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_110 :
    pcp061_odBoxOk 6
      ⟨3223, 3351, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_111 :
    pcp061_odBoxOk 6
      ⟨3351, 3479, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_112 :
    pcp061_odBoxOk 6
      ⟨3479, 3607, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_113 :
    pcp061_odBoxOk 6
      ⟨3607, 3735, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_114 :
    pcp061_odBoxOk 6
      ⟨3735, 3863, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_115 :
    pcp061_odBoxOk 6
      ⟨3863, 3991, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_116 :
    pcp061_odBoxOk 6
      ⟨3991, 4119, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_117 :
    pcp061_odBoxOk 6
      ⟨4119, 4247, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_118 :
    pcp061_odBoxOk 6
      ⟨4247, 4375, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_119 :
    pcp061_odBoxOk 6
      ⟨4375, 4631, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_120 :
    pcp061_odBoxOk 6
      ⟨4631, 4887, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_121 :
    pcp061_odBoxOk 6
      ⟨4887, 5143, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_122 :
    pcp061_odBoxOk 6
      ⟨5143, 5399, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_123 :
    pcp061_odBoxOk 6
      ⟨5399, 5655, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_124 :
    pcp061_odBoxOk 6
      ⟨11310, 11799, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od6_s0_125 :
    pcp061_odBoxOk 6
      ⟨11799, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp061_od6_s0_boxes_c0 : List OddFastBox :=
  [⟨56, 57, 8, 41, 12, 1, true⟩, ⟨57, 58, 8, 41, 10, 1, true⟩, ⟨58, 59, 8, 41, 17, 1, true⟩,
   ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 9, 1, true⟩,
   ⟨120, 121, 16, 41, 11, 1, false⟩, ⟨242, 243, 32, 41, 9, 1, false⟩,
   ⟨243, 244, 32, 41, 9, 1, false⟩, ⟨244, 245, 32, 41, 10, 1, false⟩,
   ⟨245, 246, 32, 41, 10, 1, false⟩, ⟨246, 247, 32, 41, 11, 1, false⟩,
   ⟨247, 248, 32, 41, 11, 1, false⟩, ⟨496, 497, 64, 41, 11, 1, false⟩,
   ⟨497, 498, 64, 41, 11, 1, false⟩, ⟨498, 499, 64, 41, 11, 1, false⟩,
   ⟨499, 500, 64, 41, 12, 1, false⟩, ⟨500, 501, 64, 41, 14, 1, false⟩,
   ⟨1002, 1003, 128, 41, 13, 1, false⟩, ⟨1003, 1004, 128, 41, 13, 1, false⟩,
   ⟨1004, 1005, 128, 41, 13, 1, false⟩, ⟨1005, 1006, 128, 41, 13, 1, false⟩,
   ⟨1006, 1007, 128, 41, 13, 1, false⟩, ⟨1007, 1009, 128, 41, 15, 1, false⟩,
   ⟨1009, 1011, 128, 41, 12, 1, false⟩, ⟨1011, 1013, 128, 41, 11, 1, false⟩,
   ⟨1013, 1015, 128, 41, 11, 1, false⟩, ⟨1015, 1019, 128, 41, 12, 1, false⟩,
   ⟨1019, 1023, 128, 41, 11, 1, false⟩, ⟨1023, 1027, 128, 41, 10, 1, false⟩,
   ⟨1027, 1031, 128, 40, 10, 1, false⟩, ⟨1031, 1039, 128, 40, 12, 1, false⟩,
   ⟨1039, 1047, 128, 40, 10, 1, false⟩, ⟨1047, 1055, 128, 40, 9, 1, false⟩,
   ⟨1055, 1063, 128, 40, 9, 1, false⟩, ⟨1063, 1071, 128, 40, 9, 1, false⟩,
   ⟨1071, 1079, 128, 40, 8, 1, false⟩, ⟨1079, 1087, 128, 40, 8, 1, false⟩,
   ⟨1087, 1103, 128, 40, 10, 1, false⟩, ⟨1103, 1119, 128, 40, 9, 1, false⟩,
   ⟨1119, 1135, 128, 40, 9, 1, false⟩, ⟨1135, 1151, 128, 40, 8, 1, false⟩,
   ⟨1151, 1167, 128, 40, 8, 1, false⟩, ⟨1167, 1183, 128, 39, 8, 1, false⟩,
   ⟨1183, 1199, 128, 39, 8, 1, false⟩, ⟨1199, 1215, 128, 39, 7, 1, false⟩,
   ⟨1215, 1231, 128, 39, 7, 1, false⟩, ⟨1231, 1247, 128, 39, 7, 1, false⟩,
   ⟨1247, 1263, 128, 39, 7, 1, false⟩, ⟨1263, 1279, 128, 39, 7, 1, false⟩,
   ⟨1279, 1295, 128, 39, 7, 1, false⟩, ⟨1295, 1311, 128, 38, 7, 1, false⟩,
   ⟨1311, 1327, 128, 38, 7, 1, false⟩, ⟨1327, 1343, 128, 38, 8, 1, false⟩,
   ⟨1343, 1359, 128, 38, 8, 1, false⟩, ⟨1359, 1375, 128, 38, 8, 1, false⟩,
   ⟨1375, 1391, 128, 38, 8, 1, false⟩, ⟨1391, 1407, 128, 38, 9, 1, false⟩,
   ⟨1407, 1423, 128, 38, 9, 1, false⟩, ⟨1423, 1431, 128, 37, 7, 1, false⟩,
   ⟨1431, 1439, 128, 37, 7, 1, false⟩]
def pcp061_od6_s0_boxes_c1 : List OddFastBox :=
  [⟨1439, 1447, 128, 37, 7, 1, false⟩, ⟨1447, 1455, 128, 37, 8, 1, false⟩,
   ⟨1455, 1463, 128, 37, 8, 1, false⟩, ⟨1463, 1471, 128, 37, 8, 1, false⟩,
   ⟨1471, 1479, 128, 37, 8, 1, false⟩, ⟨1479, 1487, 128, 37, 8, 1, false⟩,
   ⟨1487, 1495, 128, 37, 9, 1, false⟩, ⟨1495, 1503, 128, 37, 9, 1, false⟩,
   ⟨1503, 1511, 128, 37, 9, 1, false⟩, ⟨1511, 1519, 128, 37, 9, 1, false⟩,
   ⟨1519, 1527, 128, 37, 9, 1, false⟩, ⟨1527, 1535, 128, 37, 8, 1, false⟩,
   ⟨1535, 1543, 128, 37, 8, 1, false⟩, ⟨1543, 1551, 128, 36, 8, 1, false⟩,
   ⟨1551, 1559, 128, 36, 8, 1, false⟩, ⟨1559, 1567, 128, 36, 7, 1, false⟩,
   ⟨1567, 1575, 128, 36, 7, 1, false⟩, ⟨1575, 1591, 128, 36, 10, 1, false⟩,
   ⟨1591, 1607, 128, 36, 8, 1, false⟩, ⟨1607, 1623, 128, 36, 8, 1, false⟩,
   ⟨1623, 1639, 128, 36, 7, 1, false⟩, ⟨1639, 1655, 128, 36, 7, 1, false⟩,
   ⟨1655, 1671, 128, 36, 7, 1, false⟩, ⟨1671, 1687, 128, 35, 6, 1, false⟩,
   ⟨1687, 1703, 128, 35, 6, 1, false⟩, ⟨1703, 1719, 128, 35, 6, 1, false⟩,
   ⟨1719, 1751, 128, 35, 8, 1, false⟩, ⟨1751, 1783, 128, 35, 7, 1, false⟩,
   ⟨1783, 1815, 128, 35, 7, 1, false⟩, ⟨1815, 1847, 128, 34, 6, 1, false⟩,
   ⟨1847, 1879, 128, 34, 6, 1, false⟩, ⟨1879, 1911, 128, 34, 6, 1, false⟩,
   ⟨1911, 1943, 128, 34, 7, 0, false⟩, ⟨1943, 1975, 128, 33, 6, 0, false⟩,
   ⟨1975, 2007, 128, 33, 5, 0, false⟩, ⟨2007, 2071, 128, 33, 8, 1, false⟩,
   ⟨2071, 2135, 128, 32, 7, 1, false⟩, ⟨2135, 2199, 128, 32, 6, 0, false⟩,
   ⟨2199, 2263, 128, 31, 6, 0, false⟩, ⟨2263, 2327, 128, 31, 5, 0, false⟩,
   ⟨2327, 2391, 128, 30, 5, 0, false⟩, ⟨2391, 2455, 128, 30, 5, 0, false⟩,
   ⟨2455, 2519, 128, 29, 5, 0, false⟩, ⟨2519, 2583, 128, 29, 5, 0, false⟩,
   ⟨2583, 2647, 128, 28, 5, 0, false⟩, ⟨2647, 2711, 128, 28, 4, 0, false⟩,
   ⟨2711, 2839, 128, 27, 8, 1, false⟩, ⟨2839, 2967, 128, 26, 6, 0, false⟩,
   ⟨2967, 3095, 128, 25, 5, 0, false⟩, ⟨3095, 3223, 128, 24, 5, 0, false⟩,
   ⟨3223, 3351, 128, 23, 5, 0, false⟩, ⟨3351, 3479, 128, 22, 5, 0, false⟩,
   ⟨3479, 3607, 128, 21, 5, 0, false⟩, ⟨3607, 3735, 128, 20, 5, 0, false⟩,
   ⟨3735, 3863, 128, 19, 4, 0, false⟩, ⟨3863, 3991, 128, 18, 4, 0, false⟩,
   ⟨3991, 4119, 128, 17, 4, 0, false⟩, ⟨4119, 4247, 128, 16, 4, 0, false⟩,
   ⟨4247, 4375, 128, 15, 4, 0, false⟩, ⟨4375, 4631, 128, 14, 7, 0, false⟩]
def pcp061_od6_s0_boxes_c2 : List OddFastBox :=
  [⟨4631, 4887, 128, 12, 6, 0, false⟩, ⟨4887, 5143, 128, 10, 5, 0, false⟩,
   ⟨5143, 5399, 128, 8, 5, 0, false⟩, ⟨5399, 5655, 128, 6, 5, 0, false⟩,
   ⟨11310, 11799, 256, 4, 4, 0, false⟩, ⟨11799, 12288, 256, 2, 2, 0, false⟩]
def pcp061_od6_s0_boxes : List OddFastBox :=
  pcp061_od6_s0_boxes_c0 ++ pcp061_od6_s0_boxes_c1 ++ pcp061_od6_s0_boxes_c2
private theorem pcp061_od6_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 6 48 1 12288 256
      1439 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 6 48 1 12288 256
      56 8 (pcp061_od6_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_59 <|
  hr
private theorem pcp061_od6_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 6 48 1 12288 256
      4631 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 6 48 1 12288 256
      1439 128 (pcp061_od6_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_119 <|
  hr
private theorem pcp061_od6_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 6 48 1 12288 256
      4631 128 pcp061_od6_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od6_s0_125 <|
  checkOddSegFast_nil (by decide)
theorem pcp061_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 6 48 1 12288 256
      56 8 pcp061_od6_s0_boxes = true :=
  pcp061_od6_s0_ok_s0 <|
  pcp061_od6_s0_ok_s1 <|
  pcp061_od6_s0_ok_last

theorem pcp061_od6_s0 :
    OnRect 5177 5184 13998 13999 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp061_alpha 48 1 6
        56 8 12288 256) :=
  pcp061_oddSeg 6 56 8 (by decide) 12288 256 (by decide)
    pcp061_od6_s0_boxes rfl pcp061_od6_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
