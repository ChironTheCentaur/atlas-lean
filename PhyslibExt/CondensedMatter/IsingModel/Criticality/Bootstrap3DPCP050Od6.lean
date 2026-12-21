/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP050Core

/-!
# Parent Odd Continuum Chunk 6 for `[5177/10000,324/625]x[3499/2500,6999/5000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp050_od6_s0_0 :
    pcp050_odBoxOk 6
      ⟨56, 57, 8, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_1 :
    pcp050_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_2 :
    pcp050_odBoxOk 6
      ⟨58, 59, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_3 :
    pcp050_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_4 :
    pcp050_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_5 :
    pcp050_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_6 :
    pcp050_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_7 :
    pcp050_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_8 :
    pcp050_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_9 :
    pcp050_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_10 :
    pcp050_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_11 :
    pcp050_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_12 :
    pcp050_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_13 :
    pcp050_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_14 :
    pcp050_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_15 :
    pcp050_odBoxOk 6
      ⟨499, 500, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_16 :
    pcp050_odBoxOk 6
      ⟨1000, 1001, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_17 :
    pcp050_odBoxOk 6
      ⟨1001, 1002, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_18 :
    pcp050_odBoxOk 6
      ⟨1002, 1003, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_19 :
    pcp050_odBoxOk 6
      ⟨1003, 1004, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_20 :
    pcp050_odBoxOk 6
      ⟨1004, 1005, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_21 :
    pcp050_odBoxOk 6
      ⟨1005, 1006, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_22 :
    pcp050_odBoxOk 6
      ⟨1006, 1007, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_23 :
    pcp050_odBoxOk 6
      ⟨1007, 1009, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_24 :
    pcp050_odBoxOk 6
      ⟨1009, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_25 :
    pcp050_odBoxOk 6
      ⟨1011, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_26 :
    pcp050_odBoxOk 6
      ⟨1013, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_27 :
    pcp050_odBoxOk 6
      ⟨1017, 1021, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_28 :
    pcp050_odBoxOk 6
      ⟨1021, 1025, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_29 :
    pcp050_odBoxOk 6
      ⟨1025, 1029, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_30 :
    pcp050_odBoxOk 6
      ⟨1029, 1037, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_31 :
    pcp050_odBoxOk 6
      ⟨1037, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_32 :
    pcp050_odBoxOk 6
      ⟨1045, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_33 :
    pcp050_odBoxOk 6
      ⟨1053, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_34 :
    pcp050_odBoxOk 6
      ⟨1061, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_35 :
    pcp050_odBoxOk 6
      ⟨1069, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_36 :
    pcp050_odBoxOk 6
      ⟨1077, 1085, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_37 :
    pcp050_odBoxOk 6
      ⟨1085, 1101, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_38 :
    pcp050_odBoxOk 6
      ⟨1101, 1117, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_39 :
    pcp050_odBoxOk 6
      ⟨1117, 1133, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_40 :
    pcp050_odBoxOk 6
      ⟨1133, 1149, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_41 :
    pcp050_odBoxOk 6
      ⟨1149, 1165, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_42 :
    pcp050_odBoxOk 6
      ⟨1165, 1181, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_43 :
    pcp050_odBoxOk 6
      ⟨1181, 1197, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_44 :
    pcp050_odBoxOk 6
      ⟨1197, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_45 :
    pcp050_odBoxOk 6
      ⟨1213, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_46 :
    pcp050_odBoxOk 6
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_47 :
    pcp050_odBoxOk 6
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_48 :
    pcp050_odBoxOk 6
      ⟨1261, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_49 :
    pcp050_odBoxOk 6
      ⟨1277, 1293, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_50 :
    pcp050_odBoxOk 6
      ⟨1293, 1309, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_51 :
    pcp050_odBoxOk 6
      ⟨1309, 1325, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_52 :
    pcp050_odBoxOk 6
      ⟨1325, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_53 :
    pcp050_odBoxOk 6
      ⟨1341, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_54 :
    pcp050_odBoxOk 6
      ⟨1357, 1373, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_55 :
    pcp050_odBoxOk 6
      ⟨1373, 1389, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_56 :
    pcp050_odBoxOk 6
      ⟨1389, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_57 :
    pcp050_odBoxOk 6
      ⟨1405, 1421, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_58 :
    pcp050_odBoxOk 6
      ⟨1421, 1437, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_59 :
    pcp050_odBoxOk 6
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_60 :
    pcp050_odBoxOk 6
      ⟨1445, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_61 :
    pcp050_odBoxOk 6
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_62 :
    pcp050_odBoxOk 6
      ⟨1461, 1469, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_63 :
    pcp050_odBoxOk 6
      ⟨1469, 1477, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_64 :
    pcp050_odBoxOk 6
      ⟨1477, 1485, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_65 :
    pcp050_odBoxOk 6
      ⟨1485, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_66 :
    pcp050_odBoxOk 6
      ⟨1493, 1501, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_67 :
    pcp050_odBoxOk 6
      ⟨1501, 1509, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_68 :
    pcp050_odBoxOk 6
      ⟨1509, 1517, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_69 :
    pcp050_odBoxOk 6
      ⟨1517, 1525, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_70 :
    pcp050_odBoxOk 6
      ⟨1525, 1533, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_71 :
    pcp050_odBoxOk 6
      ⟨1533, 1541, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_72 :
    pcp050_odBoxOk 6
      ⟨1541, 1549, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_73 :
    pcp050_odBoxOk 6
      ⟨1549, 1557, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_74 :
    pcp050_odBoxOk 6
      ⟨1557, 1565, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_75 :
    pcp050_odBoxOk 6
      ⟨1565, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_76 :
    pcp050_odBoxOk 6
      ⟨1573, 1581, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_77 :
    pcp050_odBoxOk 6
      ⟨1581, 1597, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_78 :
    pcp050_odBoxOk 6
      ⟨1597, 1613, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_79 :
    pcp050_odBoxOk 6
      ⟨1613, 1629, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_80 :
    pcp050_odBoxOk 6
      ⟨1629, 1645, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_81 :
    pcp050_odBoxOk 6
      ⟨1645, 1661, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_82 :
    pcp050_odBoxOk 6
      ⟨1661, 1677, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_83 :
    pcp050_odBoxOk 6
      ⟨1677, 1693, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_84 :
    pcp050_odBoxOk 6
      ⟨1693, 1709, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_85 :
    pcp050_odBoxOk 6
      ⟨1709, 1741, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_86 :
    pcp050_odBoxOk 6
      ⟨1741, 1773, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_87 :
    pcp050_odBoxOk 6
      ⟨1773, 1805, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_88 :
    pcp050_odBoxOk 6
      ⟨1805, 1837, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_89 :
    pcp050_odBoxOk 6
      ⟨1837, 1869, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_90 :
    pcp050_odBoxOk 6
      ⟨1869, 1901, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_91 :
    pcp050_odBoxOk 6
      ⟨1901, 1933, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_92 :
    pcp050_odBoxOk 6
      ⟨1933, 1965, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_93 :
    pcp050_odBoxOk 6
      ⟨1965, 1997, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_94 :
    pcp050_odBoxOk 6
      ⟨1997, 2061, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_95 :
    pcp050_odBoxOk 6
      ⟨2061, 2125, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_96 :
    pcp050_odBoxOk 6
      ⟨2125, 2189, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_97 :
    pcp050_odBoxOk 6
      ⟨2189, 2253, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_98 :
    pcp050_odBoxOk 6
      ⟨2253, 2317, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_99 :
    pcp050_odBoxOk 6
      ⟨2317, 2381, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_100 :
    pcp050_odBoxOk 6
      ⟨2381, 2445, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_101 :
    pcp050_odBoxOk 6
      ⟨2445, 2509, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_102 :
    pcp050_odBoxOk 6
      ⟨2509, 2573, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_103 :
    pcp050_odBoxOk 6
      ⟨2573, 2637, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_104 :
    pcp050_odBoxOk 6
      ⟨2637, 2701, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_105 :
    pcp050_odBoxOk 6
      ⟨2701, 2829, 128, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_106 :
    pcp050_odBoxOk 6
      ⟨2829, 2957, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_107 :
    pcp050_odBoxOk 6
      ⟨2957, 3085, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_108 :
    pcp050_odBoxOk 6
      ⟨3085, 3213, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_109 :
    pcp050_odBoxOk 6
      ⟨3213, 3341, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_110 :
    pcp050_odBoxOk 6
      ⟨3341, 3469, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_111 :
    pcp050_odBoxOk 6
      ⟨3469, 3597, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_112 :
    pcp050_odBoxOk 6
      ⟨3597, 3725, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_113 :
    pcp050_odBoxOk 6
      ⟨3725, 3853, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_114 :
    pcp050_odBoxOk 6
      ⟨3853, 3981, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_115 :
    pcp050_odBoxOk 6
      ⟨3981, 4109, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_116 :
    pcp050_odBoxOk 6
      ⟨4109, 4237, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_117 :
    pcp050_odBoxOk 6
      ⟨4237, 4493, 128, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_118 :
    pcp050_odBoxOk 6
      ⟨4493, 4749, 128, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_119 :
    pcp050_odBoxOk 6
      ⟨4749, 5005, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_120 :
    pcp050_odBoxOk 6
      ⟨5005, 5261, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_121 :
    pcp050_odBoxOk 6
      ⟨5261, 5517, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_122 :
    pcp050_odBoxOk 6
      ⟨5517, 5773, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od6_s0_123 :
    pcp050_odBoxOk 6
      ⟨5773, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp050_od6_s0_boxes_c0 : List OddFastBox :=
  [⟨56, 57, 8, 41, 12, 1, true⟩, ⟨57, 58, 8, 41, 10, 1, true⟩, ⟨58, 59, 8, 41, 13, 1, true⟩,
   ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 9, 1, true⟩,
   ⟨120, 121, 16, 41, 11, 1, false⟩, ⟨242, 243, 32, 41, 9, 1, false⟩,
   ⟨243, 244, 32, 41, 9, 1, false⟩, ⟨244, 245, 32, 41, 10, 1, false⟩,
   ⟨245, 246, 32, 41, 10, 1, false⟩, ⟨246, 247, 32, 41, 11, 1, false⟩,
   ⟨247, 248, 32, 41, 11, 1, false⟩, ⟨496, 497, 64, 41, 11, 1, false⟩,
   ⟨497, 498, 64, 41, 11, 1, false⟩, ⟨498, 499, 64, 41, 11, 1, false⟩,
   ⟨499, 500, 64, 41, 13, 1, false⟩, ⟨1000, 1001, 128, 41, 12, 1, false⟩,
   ⟨1001, 1002, 128, 41, 12, 1, false⟩, ⟨1002, 1003, 128, 41, 13, 1, false⟩,
   ⟨1003, 1004, 128, 41, 13, 1, false⟩, ⟨1004, 1005, 128, 41, 13, 1, false⟩,
   ⟨1005, 1006, 128, 41, 13, 1, false⟩, ⟨1006, 1007, 128, 41, 12, 1, false⟩,
   ⟨1007, 1009, 128, 41, 13, 1, false⟩, ⟨1009, 1011, 128, 41, 12, 1, false⟩,
   ⟨1011, 1013, 128, 41, 11, 1, false⟩, ⟨1013, 1017, 128, 41, 13, 1, false⟩,
   ⟨1017, 1021, 128, 41, 11, 1, false⟩, ⟨1021, 1025, 128, 41, 10, 1, false⟩,
   ⟨1025, 1029, 128, 40, 10, 1, false⟩, ⟨1029, 1037, 128, 40, 12, 1, false⟩,
   ⟨1037, 1045, 128, 40, 10, 1, false⟩, ⟨1045, 1053, 128, 40, 9, 1, false⟩,
   ⟨1053, 1061, 128, 40, 9, 1, false⟩, ⟨1061, 1069, 128, 40, 9, 1, false⟩,
   ⟨1069, 1077, 128, 40, 8, 1, false⟩, ⟨1077, 1085, 128, 40, 8, 1, false⟩,
   ⟨1085, 1101, 128, 40, 10, 1, false⟩, ⟨1101, 1117, 128, 40, 9, 1, false⟩,
   ⟨1117, 1133, 128, 40, 8, 1, false⟩, ⟨1133, 1149, 128, 40, 8, 1, false⟩,
   ⟨1149, 1165, 128, 40, 8, 1, false⟩, ⟨1165, 1181, 128, 39, 8, 1, false⟩,
   ⟨1181, 1197, 128, 39, 8, 1, false⟩, ⟨1197, 1213, 128, 39, 7, 1, false⟩,
   ⟨1213, 1229, 128, 39, 7, 1, false⟩, ⟨1229, 1245, 128, 39, 7, 1, false⟩,
   ⟨1245, 1261, 128, 39, 7, 1, false⟩, ⟨1261, 1277, 128, 39, 7, 1, false⟩,
   ⟨1277, 1293, 128, 39, 7, 1, false⟩, ⟨1293, 1309, 128, 38, 7, 1, false⟩,
   ⟨1309, 1325, 128, 38, 7, 1, false⟩, ⟨1325, 1341, 128, 38, 7, 1, false⟩,
   ⟨1341, 1357, 128, 38, 7, 1, false⟩, ⟨1357, 1373, 128, 38, 8, 1, false⟩,
   ⟨1373, 1389, 128, 38, 8, 1, false⟩, ⟨1389, 1405, 128, 38, 8, 1, false⟩,
   ⟨1405, 1421, 128, 38, 9, 1, false⟩, ⟨1421, 1437, 128, 37, 9, 1, false⟩,
   ⟨1437, 1445, 128, 37, 7, 1, false⟩]
def pcp050_od6_s0_boxes_c1 : List OddFastBox :=
  [⟨1445, 1453, 128, 37, 7, 1, false⟩, ⟨1453, 1461, 128, 37, 7, 1, false⟩,
   ⟨1461, 1469, 128, 37, 8, 1, false⟩, ⟨1469, 1477, 128, 37, 8, 1, false⟩,
   ⟨1477, 1485, 128, 37, 8, 1, false⟩, ⟨1485, 1493, 128, 37, 8, 1, false⟩,
   ⟨1493, 1501, 128, 37, 8, 1, false⟩, ⟨1501, 1509, 128, 37, 8, 1, false⟩,
   ⟨1509, 1517, 128, 37, 8, 1, false⟩, ⟨1517, 1525, 128, 37, 8, 1, false⟩,
   ⟨1525, 1533, 128, 37, 8, 1, false⟩, ⟨1533, 1541, 128, 37, 8, 1, false⟩,
   ⟨1541, 1549, 128, 36, 8, 1, false⟩, ⟨1549, 1557, 128, 36, 8, 1, false⟩,
   ⟨1557, 1565, 128, 36, 8, 1, false⟩, ⟨1565, 1573, 128, 36, 7, 1, false⟩,
   ⟨1573, 1581, 128, 36, 7, 1, false⟩, ⟨1581, 1597, 128, 36, 9, 1, false⟩,
   ⟨1597, 1613, 128, 36, 8, 1, false⟩, ⟨1613, 1629, 128, 36, 8, 1, false⟩,
   ⟨1629, 1645, 128, 36, 7, 1, false⟩, ⟨1645, 1661, 128, 36, 7, 1, false⟩,
   ⟨1661, 1677, 128, 36, 7, 1, false⟩, ⟨1677, 1693, 128, 35, 6, 1, false⟩,
   ⟨1693, 1709, 128, 35, 6, 1, false⟩, ⟨1709, 1741, 128, 35, 9, 1, false⟩,
   ⟨1741, 1773, 128, 35, 7, 1, false⟩, ⟨1773, 1805, 128, 35, 7, 1, false⟩,
   ⟨1805, 1837, 128, 34, 6, 1, false⟩, ⟨1837, 1869, 128, 34, 6, 1, false⟩,
   ⟨1869, 1901, 128, 34, 6, 1, false⟩, ⟨1901, 1933, 128, 34, 5, 1, false⟩,
   ⟨1933, 1965, 128, 33, 7, 0, false⟩, ⟨1965, 1997, 128, 33, 6, 0, false⟩,
   ⟨1997, 2061, 128, 33, 8, 1, false⟩, ⟨2061, 2125, 128, 32, 7, 1, false⟩,
   ⟨2125, 2189, 128, 32, 7, 0, false⟩, ⟨2189, 2253, 128, 31, 6, 0, false⟩,
   ⟨2253, 2317, 128, 31, 5, 0, false⟩, ⟨2317, 2381, 128, 30, 5, 0, false⟩,
   ⟨2381, 2445, 128, 30, 5, 0, false⟩, ⟨2445, 2509, 128, 29, 5, 0, false⟩,
   ⟨2509, 2573, 128, 29, 5, 0, false⟩, ⟨2573, 2637, 128, 28, 5, 0, false⟩,
   ⟨2637, 2701, 128, 28, 4, 0, false⟩, ⟨2701, 2829, 128, 27, 8, 0, false⟩,
   ⟨2829, 2957, 128, 26, 6, 0, false⟩, ⟨2957, 3085, 128, 25, 5, 0, false⟩,
   ⟨3085, 3213, 128, 24, 5, 0, false⟩, ⟨3213, 3341, 128, 23, 5, 0, false⟩,
   ⟨3341, 3469, 128, 22, 5, 0, false⟩, ⟨3469, 3597, 128, 21, 5, 0, false⟩,
   ⟨3597, 3725, 128, 20, 5, 0, false⟩, ⟨3725, 3853, 128, 19, 4, 0, false⟩,
   ⟨3853, 3981, 128, 18, 4, 0, false⟩, ⟨3981, 4109, 128, 17, 4, 0, false⟩,
   ⟨4109, 4237, 128, 16, 4, 0, false⟩, ⟨4237, 4493, 128, 15, 7, 0, false⟩,
   ⟨4493, 4749, 128, 13, 6, 0, false⟩, ⟨4749, 5005, 128, 11, 5, 0, false⟩]
def pcp050_od6_s0_boxes_c2 : List OddFastBox :=
  [⟨5005, 5261, 128, 9, 5, 0, false⟩, ⟨5261, 5517, 128, 7, 5, 0, false⟩,
   ⟨5517, 5773, 128, 5, 4, 0, false⟩, ⟨5773, 6144, 128, 3, 3, 0, false⟩]
def pcp050_od6_s0_boxes : List OddFastBox :=
  pcp050_od6_s0_boxes_c0 ++ pcp050_od6_s0_boxes_c1 ++ pcp050_od6_s0_boxes_c2
private theorem pcp050_od6_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 6 48 1 6144 128
      1445 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 6 48 1 6144 128
      56 8 (pcp050_od6_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_59 <|
  hr
private theorem pcp050_od6_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 6 48 1 6144 128
      5005 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 6 48 1 6144 128
      1445 128 (pcp050_od6_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_119 <|
  hr
private theorem pcp050_od6_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 6 48 1 6144 128
      5005 128 pcp050_od6_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od6_s0_123 <|
  checkOddSegFast_nil (by decide)
theorem pcp050_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 6 48 1 6144 128
      56 8 pcp050_od6_s0_boxes = true :=
  pcp050_od6_s0_ok_s0 <|
  pcp050_od6_s0_ok_s1 <|
  pcp050_od6_s0_ok_last

theorem pcp050_od6_s0 :
    OnRect 5177 5184 13996 13998 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 6
        56 8 6144 128) :=
  pcp050_oddSeg 6 56 8 (by decide) 6144 128 (by decide)
    pcp050_od6_s0_boxes rfl pcp050_od6_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
