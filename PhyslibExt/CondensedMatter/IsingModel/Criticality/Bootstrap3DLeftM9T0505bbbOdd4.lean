/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0505bbbCore

/-!
# Mixed Odd Chunk 4 for `[0.51675,0.517]x[1.39275,1.393]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t05_05bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_05bbb_od4_0 :
    m9t05_05bbb_odBoxOk 4
      ⟨320, 321, 64, 43, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_1 :
    m9t05_05bbb_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_2 :
    m9t05_05bbb_odBoxOk 4
      ⟨323, 327, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_3 :
    m9t05_05bbb_odBoxOk 4
      ⟨327, 331, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_4 :
    m9t05_05bbb_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_5 :
    m9t05_05bbb_odBoxOk 4
      ⟨339, 347, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_6 :
    m9t05_05bbb_odBoxOk 4
      ⟨347, 355, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_7 :
    m9t05_05bbb_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_8 :
    m9t05_05bbb_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_9 :
    m9t05_05bbb_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_10 :
    m9t05_05bbb_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_11 :
    m9t05_05bbb_odBoxOk 4
      ⟨371, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_12 :
    m9t05_05bbb_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_13 :
    m9t05_05bbb_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_14 :
    m9t05_05bbb_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_15 :
    m9t05_05bbb_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_16 :
    m9t05_05bbb_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_17 :
    m9t05_05bbb_odBoxOk 4
      ⟨385, 387, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_18 :
    m9t05_05bbb_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_19 :
    m9t05_05bbb_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_20 :
    m9t05_05bbb_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_21 :
    m9t05_05bbb_odBoxOk 4
      ⟨390, 391, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_22 :
    m9t05_05bbb_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_23 :
    m9t05_05bbb_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_24 :
    m9t05_05bbb_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_25 :
    m9t05_05bbb_odBoxOk 4
      ⟨785, 787, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_26 :
    m9t05_05bbb_odBoxOk 4
      ⟨787, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_27 :
    m9t05_05bbb_odBoxOk 4
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_28 :
    m9t05_05bbb_odBoxOk 4
      ⟨791, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_29 :
    m9t05_05bbb_odBoxOk 4
      ⟨793, 797, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_30 :
    m9t05_05bbb_odBoxOk 4
      ⟨797, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_31 :
    m9t05_05bbb_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_32 :
    m9t05_05bbb_odBoxOk 4
      ⟨805, 809, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_33 :
    m9t05_05bbb_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_34 :
    m9t05_05bbb_odBoxOk 4
      ⟨813, 821, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_35 :
    m9t05_05bbb_odBoxOk 4
      ⟨821, 829, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_36 :
    m9t05_05bbb_odBoxOk 4
      ⟨829, 837, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_37 :
    m9t05_05bbb_odBoxOk 4
      ⟨837, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_38 :
    m9t05_05bbb_odBoxOk 4
      ⟨845, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_39 :
    m9t05_05bbb_odBoxOk 4
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_40 :
    m9t05_05bbb_odBoxOk 4
      ⟨861, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_41 :
    m9t05_05bbb_odBoxOk 4
      ⟨869, 885, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_42 :
    m9t05_05bbb_odBoxOk 4
      ⟨885, 901, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_43 :
    m9t05_05bbb_odBoxOk 4
      ⟨901, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_44 :
    m9t05_05bbb_odBoxOk 4
      ⟨917, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_45 :
    m9t05_05bbb_odBoxOk 4
      ⟨933, 949, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_46 :
    m9t05_05bbb_odBoxOk 4
      ⟨949, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_47 :
    m9t05_05bbb_odBoxOk 4
      ⟨965, 981, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_48 :
    m9t05_05bbb_odBoxOk 4
      ⟨981, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_49 :
    m9t05_05bbb_odBoxOk 4
      ⟨997, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_50 :
    m9t05_05bbb_odBoxOk 4
      ⟨1013, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_51 :
    m9t05_05bbb_odBoxOk 4
      ⟨1029, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_52 :
    m9t05_05bbb_odBoxOk 4
      ⟨1045, 1061, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_53 :
    m9t05_05bbb_odBoxOk 4
      ⟨1061, 1077, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_54 :
    m9t05_05bbb_odBoxOk 4
      ⟨1077, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_55 :
    m9t05_05bbb_odBoxOk 4
      ⟨1093, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_56 :
    m9t05_05bbb_odBoxOk 4
      ⟨1109, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_57 :
    m9t05_05bbb_odBoxOk 4
      ⟨1125, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_58 :
    m9t05_05bbb_odBoxOk 4
      ⟨1141, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_59 :
    m9t05_05bbb_odBoxOk 4
      ⟨1157, 1173, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_60 :
    m9t05_05bbb_odBoxOk 4
      ⟨1173, 1189, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_61 :
    m9t05_05bbb_odBoxOk 4
      ⟨1189, 1205, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_62 :
    m9t05_05bbb_odBoxOk 4
      ⟨1205, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_63 :
    m9t05_05bbb_odBoxOk 4
      ⟨1221, 1237, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_64 :
    m9t05_05bbb_odBoxOk 4
      ⟨1237, 1253, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_65 :
    m9t05_05bbb_odBoxOk 4
      ⟨1253, 1269, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_66 :
    m9t05_05bbb_odBoxOk 4
      ⟨1269, 1277, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_67 :
    m9t05_05bbb_odBoxOk 4
      ⟨1277, 1285, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_68 :
    m9t05_05bbb_odBoxOk 4
      ⟨1285, 1293, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_69 :
    m9t05_05bbb_odBoxOk 4
      ⟨1293, 1301, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_70 :
    m9t05_05bbb_odBoxOk 4
      ⟨1301, 1309, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_71 :
    m9t05_05bbb_odBoxOk 4
      ⟨1309, 1317, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_72 :
    m9t05_05bbb_odBoxOk 4
      ⟨1317, 1325, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_73 :
    m9t05_05bbb_odBoxOk 4
      ⟨1325, 1333, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_74 :
    m9t05_05bbb_odBoxOk 4
      ⟨1333, 1337, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_75 :
    m9t05_05bbb_odBoxOk 4
      ⟨1337, 1341, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_76 :
    m9t05_05bbb_odBoxOk 4
      ⟨1341, 1345, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_77 :
    m9t05_05bbb_odBoxOk 4
      ⟨1345, 1349, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_78 :
    m9t05_05bbb_odBoxOk 4
      ⟨1349, 1353, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_79 :
    m9t05_05bbb_odBoxOk 4
      ⟨1353, 1357, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_80 :
    m9t05_05bbb_odBoxOk 4
      ⟨1357, 1361, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_81 :
    m9t05_05bbb_odBoxOk 4
      ⟨1361, 1365, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_82 :
    m9t05_05bbb_odBoxOk 4
      ⟨1365, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_83 :
    m9t05_05bbb_odBoxOk 4
      ⟨1369, 1373, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_84 :
    m9t05_05bbb_odBoxOk 4
      ⟨1373, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_85 :
    m9t05_05bbb_odBoxOk 4
      ⟨1377, 1381, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_86 :
    m9t05_05bbb_odBoxOk 4
      ⟨1381, 1385, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_87 :
    m9t05_05bbb_odBoxOk 4
      ⟨1385, 1389, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_88 :
    m9t05_05bbb_odBoxOk 4
      ⟨1389, 1397, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_89 :
    m9t05_05bbb_odBoxOk 4
      ⟨1397, 1405, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_90 :
    m9t05_05bbb_odBoxOk 4
      ⟨1405, 1413, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_91 :
    m9t05_05bbb_odBoxOk 4
      ⟨1413, 1421, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_92 :
    m9t05_05bbb_odBoxOk 4
      ⟨1421, 1429, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_93 :
    m9t05_05bbb_odBoxOk 4
      ⟨1429, 1437, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_94 :
    m9t05_05bbb_odBoxOk 4
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_95 :
    m9t05_05bbb_odBoxOk 4
      ⟨1445, 1461, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_96 :
    m9t05_05bbb_odBoxOk 4
      ⟨1461, 1477, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_97 :
    m9t05_05bbb_odBoxOk 4
      ⟨1477, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_98 :
    m9t05_05bbb_odBoxOk 4
      ⟨1493, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_99 :
    m9t05_05bbb_odBoxOk 4
      ⟨1509, 1525, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_100 :
    m9t05_05bbb_odBoxOk 4
      ⟨1525, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_101 :
    m9t05_05bbb_odBoxOk 4
      ⟨1541, 1557, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_102 :
    m9t05_05bbb_odBoxOk 4
      ⟨1557, 1573, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_103 :
    m9t05_05bbb_odBoxOk 4
      ⟨1573, 1589, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_104 :
    m9t05_05bbb_odBoxOk 4
      ⟨1589, 1621, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_105 :
    m9t05_05bbb_odBoxOk 4
      ⟨1621, 1653, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_106 :
    m9t05_05bbb_odBoxOk 4
      ⟨1653, 1685, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_107 :
    m9t05_05bbb_odBoxOk 4
      ⟨1685, 1717, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_108 :
    m9t05_05bbb_odBoxOk 4
      ⟨1717, 1749, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_109 :
    m9t05_05bbb_odBoxOk 4
      ⟨1749, 1781, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_110 :
    m9t05_05bbb_odBoxOk 4
      ⟨1781, 1813, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_111 :
    m9t05_05bbb_odBoxOk 4
      ⟨1813, 1845, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_112 :
    m9t05_05bbb_odBoxOk 4
      ⟨1845, 1877, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_113 :
    m9t05_05bbb_odBoxOk 4
      ⟨1877, 1909, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_114 :
    m9t05_05bbb_odBoxOk 4
      ⟨1909, 1973, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_115 :
    m9t05_05bbb_odBoxOk 4
      ⟨1973, 2037, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_116 :
    m9t05_05bbb_odBoxOk 4
      ⟨2037, 2101, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_117 :
    m9t05_05bbb_odBoxOk 4
      ⟨2101, 2165, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_118 :
    m9t05_05bbb_odBoxOk 4
      ⟨2165, 2229, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_119 :
    m9t05_05bbb_odBoxOk 4
      ⟨2229, 2293, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_120 :
    m9t05_05bbb_odBoxOk 4
      ⟨2293, 2357, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_121 :
    m9t05_05bbb_odBoxOk 4
      ⟨2357, 2421, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_122 :
    m9t05_05bbb_odBoxOk 4
      ⟨2421, 2485, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_123 :
    m9t05_05bbb_odBoxOk 4
      ⟨2485, 2549, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_124 :
    m9t05_05bbb_odBoxOk 4
      ⟨2549, 2613, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_125 :
    m9t05_05bbb_odBoxOk 4
      ⟨2613, 2677, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_126 :
    m9t05_05bbb_odBoxOk 4
      ⟨2677, 2741, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_127 :
    m9t05_05bbb_odBoxOk 4
      ⟨2741, 2869, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_128 :
    m9t05_05bbb_odBoxOk 4
      ⟨2869, 2997, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_129 :
    m9t05_05bbb_odBoxOk 4
      ⟨2997, 3125, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_130 :
    m9t05_05bbb_odBoxOk 4
      ⟨3125, 3253, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_131 :
    m9t05_05bbb_odBoxOk 4
      ⟨3253, 3381, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_132 :
    m9t05_05bbb_odBoxOk 4
      ⟨3381, 3509, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_133 :
    m9t05_05bbb_odBoxOk 4
      ⟨3509, 3637, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_134 :
    m9t05_05bbb_odBoxOk 4
      ⟨3637, 3765, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_135 :
    m9t05_05bbb_odBoxOk 4
      ⟨3765, 3893, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_136 :
    m9t05_05bbb_odBoxOk 4
      ⟨3893, 4021, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_137 :
    m9t05_05bbb_odBoxOk 4
      ⟨4021, 4149, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_138 :
    m9t05_05bbb_odBoxOk 4
      ⟨4149, 4277, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_139 :
    m9t05_05bbb_odBoxOk 4
      ⟨4277, 4405, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_140 :
    m9t05_05bbb_odBoxOk 4
      ⟨4405, 4533, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_141 :
    m9t05_05bbb_odBoxOk 4
      ⟨4533, 4789, 128, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_142 :
    m9t05_05bbb_odBoxOk 4
      ⟨4789, 5045, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_143 :
    m9t05_05bbb_odBoxOk 4
      ⟨5045, 5301, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_144 :
    m9t05_05bbb_odBoxOk 4
      ⟨5301, 5557, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_145 :
    m9t05_05bbb_odBoxOk 4
      ⟨5557, 5813, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_146 :
    m9t05_05bbb_odBoxOk 4
      ⟨5813, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_pPos m9t05_05bbb_pNeg m9t05_05bbb_pPosCol m9t05_05bbb_pNegCol
      2067 2068 5571 5572 4000 4
      48 1
      1173 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_pPos m9t05_05bbb_pNeg m9t05_05bbb_pPosCol m9t05_05bbb_pNegCol
      2067 2068 5571 5572 4000 4
      48 1
      5 1 (m9t05_05bbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_59 <|
  hr
private theorem m9t05_05bbb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_pPos m9t05_05bbb_pNeg m9t05_05bbb_pPosCol m9t05_05bbb_pNegCol
      2067 2068 5571 5572 4000 4
      48 1
      2293 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_pPos m9t05_05bbb_pNeg m9t05_05bbb_pPosCol m9t05_05bbb_pNegCol
      2067 2068 5571 5572 4000 4
      48 1
      1173 128 (m9t05_05bbb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_119 <|
  hr
private theorem m9t05_05bbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_pPos m9t05_05bbb_pNeg m9t05_05bbb_pPosCol m9t05_05bbb_pNegCol
      2067 2068 5571 5572 4000 4
      48 1
      2293 128 m9t05_05bbb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_od4_146 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05_05bbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_pPos m9t05_05bbb_pNeg m9t05_05bbb_pPosCol m9t05_05bbb_pNegCol
      2067 2068 5571 5572 4000 4
      48 1
      5 1 m9t05_05bbb_od4_boxes = true :=
  m9t05_05bbb_od4_ok_s0 <|
  m9t05_05bbb_od4_ok_s1 <|
  m9t05_05bbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
