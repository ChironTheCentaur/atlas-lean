/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S106Core

/-!
# Mixed Odd Chunk 6 for `[0.5177,0.5184]x[1.393,1.3935]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6s1_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_06_od6_0 :
    b6s1_06_odBoxOk 6
      ⟨56, 57, 8, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_1 :
    b6s1_06_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_2 :
    b6s1_06_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_3 :
    b6s1_06_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_4 :
    b6s1_06_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_5 :
    b6s1_06_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_6 :
    b6s1_06_odBoxOk 6
      ⟨120, 121, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_7 :
    b6s1_06_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_8 :
    b6s1_06_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_9 :
    b6s1_06_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_10 :
    b6s1_06_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_11 :
    b6s1_06_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_12 :
    b6s1_06_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_13 :
    b6s1_06_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_14 :
    b6s1_06_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_15 :
    b6s1_06_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_16 :
    b6s1_06_odBoxOk 6
      ⟨499, 500, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_17 :
    b6s1_06_odBoxOk 6
      ⟨500, 501, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_18 :
    b6s1_06_odBoxOk 6
      ⟨1002, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_19 :
    b6s1_06_odBoxOk 6
      ⟨1003, 1004, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_20 :
    b6s1_06_odBoxOk 6
      ⟨1004, 1005, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_21 :
    b6s1_06_odBoxOk 6
      ⟨1005, 1007, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_22 :
    b6s1_06_odBoxOk 6
      ⟨1007, 1009, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_23 :
    b6s1_06_odBoxOk 6
      ⟨1009, 1011, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_24 :
    b6s1_06_odBoxOk 6
      ⟨1011, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_25 :
    b6s1_06_odBoxOk 6
      ⟨1013, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_26 :
    b6s1_06_odBoxOk 6
      ⟨1017, 1021, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_27 :
    b6s1_06_odBoxOk 6
      ⟨1021, 1025, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_28 :
    b6s1_06_odBoxOk 6
      ⟨1025, 1029, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_29 :
    b6s1_06_odBoxOk 6
      ⟨1029, 1037, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_30 :
    b6s1_06_odBoxOk 6
      ⟨1037, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_31 :
    b6s1_06_odBoxOk 6
      ⟨1045, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_32 :
    b6s1_06_odBoxOk 6
      ⟨1053, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_33 :
    b6s1_06_odBoxOk 6
      ⟨1061, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_34 :
    b6s1_06_odBoxOk 6
      ⟨1069, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_35 :
    b6s1_06_odBoxOk 6
      ⟨1077, 1085, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_36 :
    b6s1_06_odBoxOk 6
      ⟨1085, 1101, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_37 :
    b6s1_06_odBoxOk 6
      ⟨1101, 1117, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_38 :
    b6s1_06_odBoxOk 6
      ⟨1117, 1133, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_39 :
    b6s1_06_odBoxOk 6
      ⟨1133, 1149, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_40 :
    b6s1_06_odBoxOk 6
      ⟨1149, 1165, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_41 :
    b6s1_06_odBoxOk 6
      ⟨1165, 1181, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_42 :
    b6s1_06_odBoxOk 6
      ⟨1181, 1197, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_43 :
    b6s1_06_odBoxOk 6
      ⟨1197, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_44 :
    b6s1_06_odBoxOk 6
      ⟨1213, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_45 :
    b6s1_06_odBoxOk 6
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_46 :
    b6s1_06_odBoxOk 6
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_47 :
    b6s1_06_odBoxOk 6
      ⟨1261, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_48 :
    b6s1_06_odBoxOk 6
      ⟨1277, 1293, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_49 :
    b6s1_06_odBoxOk 6
      ⟨1293, 1309, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_50 :
    b6s1_06_odBoxOk 6
      ⟨1309, 1325, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_51 :
    b6s1_06_odBoxOk 6
      ⟨1325, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_52 :
    b6s1_06_odBoxOk 6
      ⟨1341, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_53 :
    b6s1_06_odBoxOk 6
      ⟨1357, 1373, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_54 :
    b6s1_06_odBoxOk 6
      ⟨1373, 1389, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_55 :
    b6s1_06_odBoxOk 6
      ⟨1389, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_56 :
    b6s1_06_odBoxOk 6
      ⟨1405, 1421, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_57 :
    b6s1_06_odBoxOk 6
      ⟨1421, 1437, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_58 :
    b6s1_06_odBoxOk 6
      ⟨1437, 1453, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_59 :
    b6s1_06_odBoxOk 6
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_60 :
    b6s1_06_odBoxOk 6
      ⟨1461, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_61 :
    b6s1_06_odBoxOk 6
      ⟨1469, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_62 :
    b6s1_06_odBoxOk 6
      ⟨1477, 1485, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_63 :
    b6s1_06_odBoxOk 6
      ⟨1485, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_64 :
    b6s1_06_odBoxOk 6
      ⟨1493, 1501, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_65 :
    b6s1_06_odBoxOk 6
      ⟨1501, 1509, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_66 :
    b6s1_06_odBoxOk 6
      ⟨1509, 1517, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_67 :
    b6s1_06_odBoxOk 6
      ⟨1517, 1525, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_68 :
    b6s1_06_odBoxOk 6
      ⟨1525, 1533, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_69 :
    b6s1_06_odBoxOk 6
      ⟨1533, 1541, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_70 :
    b6s1_06_odBoxOk 6
      ⟨1541, 1549, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_71 :
    b6s1_06_odBoxOk 6
      ⟨1549, 1557, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_72 :
    b6s1_06_odBoxOk 6
      ⟨1557, 1565, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_73 :
    b6s1_06_odBoxOk 6
      ⟨1565, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_74 :
    b6s1_06_odBoxOk 6
      ⟨1573, 1581, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_75 :
    b6s1_06_odBoxOk 6
      ⟨1581, 1597, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_76 :
    b6s1_06_odBoxOk 6
      ⟨1597, 1613, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_77 :
    b6s1_06_odBoxOk 6
      ⟨1613, 1629, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_78 :
    b6s1_06_odBoxOk 6
      ⟨1629, 1645, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_79 :
    b6s1_06_odBoxOk 6
      ⟨1645, 1661, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_80 :
    b6s1_06_odBoxOk 6
      ⟨1661, 1677, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_81 :
    b6s1_06_odBoxOk 6
      ⟨1677, 1693, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_82 :
    b6s1_06_odBoxOk 6
      ⟨1693, 1709, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_83 :
    b6s1_06_odBoxOk 6
      ⟨1709, 1725, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_84 :
    b6s1_06_odBoxOk 6
      ⟨1725, 1757, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_85 :
    b6s1_06_odBoxOk 6
      ⟨1757, 1789, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_86 :
    b6s1_06_odBoxOk 6
      ⟨1789, 1821, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_87 :
    b6s1_06_odBoxOk 6
      ⟨1821, 1853, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_88 :
    b6s1_06_odBoxOk 6
      ⟨1853, 1885, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_89 :
    b6s1_06_odBoxOk 6
      ⟨1885, 1917, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_90 :
    b6s1_06_odBoxOk 6
      ⟨1917, 1949, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_91 :
    b6s1_06_odBoxOk 6
      ⟨1949, 1981, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_92 :
    b6s1_06_odBoxOk 6
      ⟨1981, 2013, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_93 :
    b6s1_06_odBoxOk 6
      ⟨2013, 2077, 128, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_94 :
    b6s1_06_odBoxOk 6
      ⟨2077, 2141, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_95 :
    b6s1_06_odBoxOk 6
      ⟨2141, 2205, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_96 :
    b6s1_06_odBoxOk 6
      ⟨2205, 2269, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_97 :
    b6s1_06_odBoxOk 6
      ⟨2269, 2333, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_98 :
    b6s1_06_odBoxOk 6
      ⟨2333, 2397, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_99 :
    b6s1_06_odBoxOk 6
      ⟨2397, 2461, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_100 :
    b6s1_06_odBoxOk 6
      ⟨2461, 2525, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_101 :
    b6s1_06_odBoxOk 6
      ⟨2525, 2589, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_102 :
    b6s1_06_odBoxOk 6
      ⟨2589, 2653, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_103 :
    b6s1_06_odBoxOk 6
      ⟨2653, 2717, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_104 :
    b6s1_06_odBoxOk 6
      ⟨2717, 2845, 128, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_105 :
    b6s1_06_odBoxOk 6
      ⟨2845, 2973, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_106 :
    b6s1_06_odBoxOk 6
      ⟨2973, 3101, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_107 :
    b6s1_06_odBoxOk 6
      ⟨3101, 3229, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_108 :
    b6s1_06_odBoxOk 6
      ⟨3229, 3357, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_109 :
    b6s1_06_odBoxOk 6
      ⟨3357, 3485, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_110 :
    b6s1_06_odBoxOk 6
      ⟨3485, 3613, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_111 :
    b6s1_06_odBoxOk 6
      ⟨3613, 3741, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_112 :
    b6s1_06_odBoxOk 6
      ⟨3741, 3869, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_113 :
    b6s1_06_odBoxOk 6
      ⟨3869, 3997, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_114 :
    b6s1_06_odBoxOk 6
      ⟨3997, 4125, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_115 :
    b6s1_06_odBoxOk 6
      ⟨4125, 4253, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_116 :
    b6s1_06_odBoxOk 6
      ⟨4253, 4381, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_117 :
    b6s1_06_odBoxOk 6
      ⟨4381, 4637, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_118 :
    b6s1_06_odBoxOk 6
      ⟨4637, 4893, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_119 :
    b6s1_06_odBoxOk 6
      ⟨4893, 5149, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_120 :
    b6s1_06_odBoxOk 6
      ⟨5149, 5405, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_121 :
    b6s1_06_odBoxOk 6
      ⟨5405, 5661, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_122 :
    b6s1_06_odBoxOk 6
      ⟨11322, 11805, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_123 :
    b6s1_06_odBoxOk 6
      ⟨11805, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_06_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_06_pPos b6s1_06_pNeg b6s1_06_pPosCol b6s1_06_pNegCol
      5177 5184 13930 13935 10000 6
      48 1
      1461 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_06_pPos b6s1_06_pNeg b6s1_06_pPosCol b6s1_06_pNegCol
      5177 5184 13930 13935 10000 6
      48 1
      7 1 (b6s1_06_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_59 <|
  hr
private theorem b6s1_06_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_06_pPos b6s1_06_pNeg b6s1_06_pPosCol b6s1_06_pNegCol
      5177 5184 13930 13935 10000 6
      48 1
      5149 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_06_pPos b6s1_06_pNeg b6s1_06_pPosCol b6s1_06_pNegCol
      5177 5184 13930 13935 10000 6
      48 1
      1461 128 (b6s1_06_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_119 <|
  hr
private theorem b6s1_06_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_06_pPos b6s1_06_pNeg b6s1_06_pPosCol b6s1_06_pNegCol
      5177 5184 13930 13935 10000 6
      48 1
      5149 128 b6s1_06_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_06_od6_123 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s1_06_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_06_pPos b6s1_06_pNeg b6s1_06_pPosCol b6s1_06_pNegCol
      5177 5184 13930 13935 10000 6
      48 1
      7 1 b6s1_06_od6_boxes = true :=
  b6s1_06_od6_ok_s0 <|
  b6s1_06_od6_ok_s1 <|
  b6s1_06_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
