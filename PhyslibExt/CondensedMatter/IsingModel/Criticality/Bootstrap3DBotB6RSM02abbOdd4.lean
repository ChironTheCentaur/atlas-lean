/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abbCore

/-!
# Mixed Odd Chunk 4 for `[0.517531,0.517563]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6rsm_02abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02abb_od4_0 :
    b6rsm_02abb_odBoxOk 4
      ⟨160, 161, 32, 43, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_1 :
    b6rsm_02abb_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_2 :
    b6rsm_02abb_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_3 :
    b6rsm_02abb_odBoxOk 4
      ⟨165, 169, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_4 :
    b6rsm_02abb_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_5 :
    b6rsm_02abb_odBoxOk 4
      ⟨173, 177, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_6 :
    b6rsm_02abb_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_7 :
    b6rsm_02abb_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_8 :
    b6rsm_02abb_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_9 :
    b6rsm_02abb_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_10 :
    b6rsm_02abb_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_11 :
    b6rsm_02abb_odBoxOk 4
      ⟨187, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_12 :
    b6rsm_02abb_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_13 :
    b6rsm_02abb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_14 :
    b6rsm_02abb_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_15 :
    b6rsm_02abb_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_16 :
    b6rsm_02abb_odBoxOk 4
      ⟨193, 194, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_17 :
    b6rsm_02abb_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_18 :
    b6rsm_02abb_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_19 :
    b6rsm_02abb_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_20 :
    b6rsm_02abb_odBoxOk 4
      ⟨391, 392, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_21 :
    b6rsm_02abb_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_22 :
    b6rsm_02abb_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_23 :
    b6rsm_02abb_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_24 :
    b6rsm_02abb_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_25 :
    b6rsm_02abb_odBoxOk 4
      ⟨788, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_26 :
    b6rsm_02abb_odBoxOk 4
      ⟨789, 791, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_27 :
    b6rsm_02abb_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_28 :
    b6rsm_02abb_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_29 :
    b6rsm_02abb_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_30 :
    b6rsm_02abb_odBoxOk 4
      ⟨797, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_31 :
    b6rsm_02abb_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_32 :
    b6rsm_02abb_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_33 :
    b6rsm_02abb_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_34 :
    b6rsm_02abb_odBoxOk 4
      ⟨813, 821, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_35 :
    b6rsm_02abb_odBoxOk 4
      ⟨821, 829, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_36 :
    b6rsm_02abb_odBoxOk 4
      ⟨829, 837, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_37 :
    b6rsm_02abb_odBoxOk 4
      ⟨837, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_38 :
    b6rsm_02abb_odBoxOk 4
      ⟨845, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_39 :
    b6rsm_02abb_odBoxOk 4
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_40 :
    b6rsm_02abb_odBoxOk 4
      ⟨861, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_41 :
    b6rsm_02abb_odBoxOk 4
      ⟨869, 885, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_42 :
    b6rsm_02abb_odBoxOk 4
      ⟨885, 901, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_43 :
    b6rsm_02abb_odBoxOk 4
      ⟨901, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_44 :
    b6rsm_02abb_odBoxOk 4
      ⟨917, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_45 :
    b6rsm_02abb_odBoxOk 4
      ⟨933, 949, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_46 :
    b6rsm_02abb_odBoxOk 4
      ⟨949, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_47 :
    b6rsm_02abb_odBoxOk 4
      ⟨965, 981, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_48 :
    b6rsm_02abb_odBoxOk 4
      ⟨981, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_49 :
    b6rsm_02abb_odBoxOk 4
      ⟨997, 1013, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_50 :
    b6rsm_02abb_odBoxOk 4
      ⟨1013, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_51 :
    b6rsm_02abb_odBoxOk 4
      ⟨1029, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_52 :
    b6rsm_02abb_odBoxOk 4
      ⟨1045, 1061, 128, 40, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_53 :
    b6rsm_02abb_odBoxOk 4
      ⟨1061, 1077, 128, 40, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_54 :
    b6rsm_02abb_odBoxOk 4
      ⟨1077, 1093, 128, 40, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_55 :
    b6rsm_02abb_odBoxOk 4
      ⟨1093, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_56 :
    b6rsm_02abb_odBoxOk 4
      ⟨1109, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_57 :
    b6rsm_02abb_odBoxOk 4
      ⟨1125, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_58 :
    b6rsm_02abb_odBoxOk 4
      ⟨1141, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_59 :
    b6rsm_02abb_odBoxOk 4
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_60 :
    b6rsm_02abb_odBoxOk 4
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_61 :
    b6rsm_02abb_odBoxOk 4
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_62 :
    b6rsm_02abb_odBoxOk 4
      ⟨1205, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_63 :
    b6rsm_02abb_odBoxOk 4
      ⟨1221, 1237, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_64 :
    b6rsm_02abb_odBoxOk 4
      ⟨1237, 1253, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_65 :
    b6rsm_02abb_odBoxOk 4
      ⟨1253, 1269, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_66 :
    b6rsm_02abb_odBoxOk 4
      ⟨1269, 1285, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_67 :
    b6rsm_02abb_odBoxOk 4
      ⟨1285, 1301, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_68 :
    b6rsm_02abb_odBoxOk 4
      ⟨1301, 1309, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_69 :
    b6rsm_02abb_odBoxOk 4
      ⟨1309, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_70 :
    b6rsm_02abb_odBoxOk 4
      ⟨1317, 1325, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_71 :
    b6rsm_02abb_odBoxOk 4
      ⟨1325, 1333, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_72 :
    b6rsm_02abb_odBoxOk 4
      ⟨1333, 1341, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_73 :
    b6rsm_02abb_odBoxOk 4
      ⟨1341, 1349, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_74 :
    b6rsm_02abb_odBoxOk 4
      ⟨1349, 1357, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_75 :
    b6rsm_02abb_odBoxOk 4
      ⟨1357, 1365, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_76 :
    b6rsm_02abb_odBoxOk 4
      ⟨1365, 1373, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_77 :
    b6rsm_02abb_odBoxOk 4
      ⟨1373, 1381, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_78 :
    b6rsm_02abb_odBoxOk 4
      ⟨1381, 1389, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_79 :
    b6rsm_02abb_odBoxOk 4
      ⟨1389, 1397, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_80 :
    b6rsm_02abb_odBoxOk 4
      ⟨1397, 1405, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_81 :
    b6rsm_02abb_odBoxOk 4
      ⟨1405, 1413, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_82 :
    b6rsm_02abb_odBoxOk 4
      ⟨1413, 1421, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_83 :
    b6rsm_02abb_odBoxOk 4
      ⟨1421, 1429, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_84 :
    b6rsm_02abb_odBoxOk 4
      ⟨1429, 1437, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_85 :
    b6rsm_02abb_odBoxOk 4
      ⟨1437, 1445, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_86 :
    b6rsm_02abb_odBoxOk 4
      ⟨1445, 1453, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_87 :
    b6rsm_02abb_odBoxOk 4
      ⟨1453, 1461, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_88 :
    b6rsm_02abb_odBoxOk 4
      ⟨1461, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_89 :
    b6rsm_02abb_odBoxOk 4
      ⟨1469, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_90 :
    b6rsm_02abb_odBoxOk 4
      ⟨1477, 1485, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_91 :
    b6rsm_02abb_odBoxOk 4
      ⟨1485, 1501, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_92 :
    b6rsm_02abb_odBoxOk 4
      ⟨1501, 1517, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_93 :
    b6rsm_02abb_odBoxOk 4
      ⟨1517, 1533, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_94 :
    b6rsm_02abb_odBoxOk 4
      ⟨1533, 1549, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_95 :
    b6rsm_02abb_odBoxOk 4
      ⟨1549, 1565, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_96 :
    b6rsm_02abb_odBoxOk 4
      ⟨1565, 1581, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_97 :
    b6rsm_02abb_odBoxOk 4
      ⟨1581, 1597, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_98 :
    b6rsm_02abb_odBoxOk 4
      ⟨1597, 1613, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_99 :
    b6rsm_02abb_odBoxOk 4
      ⟨1613, 1629, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_100 :
    b6rsm_02abb_odBoxOk 4
      ⟨1629, 1645, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_101 :
    b6rsm_02abb_odBoxOk 4
      ⟨1645, 1677, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_102 :
    b6rsm_02abb_odBoxOk 4
      ⟨1677, 1709, 128, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_103 :
    b6rsm_02abb_odBoxOk 4
      ⟨1709, 1741, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_104 :
    b6rsm_02abb_odBoxOk 4
      ⟨1741, 1773, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_105 :
    b6rsm_02abb_odBoxOk 4
      ⟨1773, 1805, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_106 :
    b6rsm_02abb_odBoxOk 4
      ⟨1805, 1837, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_107 :
    b6rsm_02abb_odBoxOk 4
      ⟨1837, 1869, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_108 :
    b6rsm_02abb_odBoxOk 4
      ⟨1869, 1901, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_109 :
    b6rsm_02abb_odBoxOk 4
      ⟨1901, 1933, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_110 :
    b6rsm_02abb_odBoxOk 4
      ⟨1933, 1965, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_111 :
    b6rsm_02abb_odBoxOk 4
      ⟨1965, 1997, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_112 :
    b6rsm_02abb_odBoxOk 4
      ⟨1997, 2029, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_113 :
    b6rsm_02abb_odBoxOk 4
      ⟨2029, 2093, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_114 :
    b6rsm_02abb_odBoxOk 4
      ⟨2093, 2157, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_115 :
    b6rsm_02abb_odBoxOk 4
      ⟨2157, 2221, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_116 :
    b6rsm_02abb_odBoxOk 4
      ⟨2221, 2285, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_117 :
    b6rsm_02abb_odBoxOk 4
      ⟨2285, 2349, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_118 :
    b6rsm_02abb_odBoxOk 4
      ⟨2349, 2413, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_119 :
    b6rsm_02abb_odBoxOk 4
      ⟨2413, 2477, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_120 :
    b6rsm_02abb_odBoxOk 4
      ⟨2477, 2541, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_121 :
    b6rsm_02abb_odBoxOk 4
      ⟨2541, 2605, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_122 :
    b6rsm_02abb_odBoxOk 4
      ⟨2605, 2669, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_123 :
    b6rsm_02abb_odBoxOk 4
      ⟨2669, 2733, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_124 :
    b6rsm_02abb_odBoxOk 4
      ⟨2733, 2797, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_125 :
    b6rsm_02abb_odBoxOk 4
      ⟨2797, 2861, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_126 :
    b6rsm_02abb_odBoxOk 4
      ⟨2861, 2989, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_127 :
    b6rsm_02abb_odBoxOk 4
      ⟨2989, 3117, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_128 :
    b6rsm_02abb_odBoxOk 4
      ⟨3117, 3245, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_129 :
    b6rsm_02abb_odBoxOk 4
      ⟨3245, 3373, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_130 :
    b6rsm_02abb_odBoxOk 4
      ⟨3373, 3501, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_131 :
    b6rsm_02abb_odBoxOk 4
      ⟨3501, 3629, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_132 :
    b6rsm_02abb_odBoxOk 4
      ⟨3629, 3757, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_133 :
    b6rsm_02abb_odBoxOk 4
      ⟨3757, 3885, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_134 :
    b6rsm_02abb_odBoxOk 4
      ⟨3885, 4013, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_135 :
    b6rsm_02abb_odBoxOk 4
      ⟨4013, 4141, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_136 :
    b6rsm_02abb_odBoxOk 4
      ⟨4141, 4269, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_137 :
    b6rsm_02abb_odBoxOk 4
      ⟨4269, 4397, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_138 :
    b6rsm_02abb_odBoxOk 4
      ⟨4397, 4525, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_139 :
    b6rsm_02abb_odBoxOk 4
      ⟨4525, 4653, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_140 :
    b6rsm_02abb_odBoxOk 4
      ⟨4653, 4909, 128, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_141 :
    b6rsm_02abb_odBoxOk 4
      ⟨4909, 5165, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_142 :
    b6rsm_02abb_odBoxOk 4
      ⟨5165, 5421, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_143 :
    b6rsm_02abb_odBoxOk 4
      ⟨5421, 5677, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_144 :
    b6rsm_02abb_odBoxOk 4
      ⟨11354, 11821, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_145 :
    b6rsm_02abb_odBoxOk 4
      ⟨11821, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 4
      48 1
      1173 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 4
      48 1
      5 1 (b6rsm_02abb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_59 <|
  hr
private theorem b6rsm_02abb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 4
      48 1
      2477 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 4
      48 1
      1173 128 (b6rsm_02abb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_119 <|
  hr
private theorem b6rsm_02abb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 4
      48 1
      2477 128 b6rsm_02abb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od4_145 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rsm_02abb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 4
      48 1
      5 1 b6rsm_02abb_od4_boxes = true :=
  b6rsm_02abb_od4_ok_s0 <|
  b6rsm_02abb_od4_ok_s1 <|
  b6rsm_02abb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
