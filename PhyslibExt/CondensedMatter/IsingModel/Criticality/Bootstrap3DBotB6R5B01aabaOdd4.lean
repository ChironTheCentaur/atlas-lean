/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B01aabaCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.517744]x[1.3997,1.3998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6r5b_01aaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5b_01aaba_od4_0 :
    b6r5b_01aaba_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_1 :
    b6r5b_01aaba_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_2 :
    b6r5b_01aaba_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_3 :
    b6r5b_01aaba_odBoxOk 4
      ⟨165, 169, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_4 :
    b6r5b_01aaba_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_5 :
    b6r5b_01aaba_odBoxOk 4
      ⟨173, 177, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_6 :
    b6r5b_01aaba_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_7 :
    b6r5b_01aaba_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_8 :
    b6r5b_01aaba_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_9 :
    b6r5b_01aaba_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_10 :
    b6r5b_01aaba_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_11 :
    b6r5b_01aaba_odBoxOk 4
      ⟨187, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_12 :
    b6r5b_01aaba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_13 :
    b6r5b_01aaba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_14 :
    b6r5b_01aaba_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_15 :
    b6r5b_01aaba_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_16 :
    b6r5b_01aaba_odBoxOk 4
      ⟨193, 194, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_17 :
    b6r5b_01aaba_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_18 :
    b6r5b_01aaba_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_19 :
    b6r5b_01aaba_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_20 :
    b6r5b_01aaba_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_21 :
    b6r5b_01aaba_odBoxOk 4
      ⟨392, 393, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_22 :
    b6r5b_01aaba_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_23 :
    b6r5b_01aaba_odBoxOk 4
      ⟨787, 789, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_24 :
    b6r5b_01aaba_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_25 :
    b6r5b_01aaba_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_26 :
    b6r5b_01aaba_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_27 :
    b6r5b_01aaba_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_28 :
    b6r5b_01aaba_odBoxOk 4
      ⟨797, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_29 :
    b6r5b_01aaba_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_30 :
    b6r5b_01aaba_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_31 :
    b6r5b_01aaba_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_32 :
    b6r5b_01aaba_odBoxOk 4
      ⟨813, 821, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_33 :
    b6r5b_01aaba_odBoxOk 4
      ⟨821, 829, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_34 :
    b6r5b_01aaba_odBoxOk 4
      ⟨829, 837, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_35 :
    b6r5b_01aaba_odBoxOk 4
      ⟨837, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_36 :
    b6r5b_01aaba_odBoxOk 4
      ⟨845, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_37 :
    b6r5b_01aaba_odBoxOk 4
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_38 :
    b6r5b_01aaba_odBoxOk 4
      ⟨861, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_39 :
    b6r5b_01aaba_odBoxOk 4
      ⟨869, 885, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_40 :
    b6r5b_01aaba_odBoxOk 4
      ⟨885, 901, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_41 :
    b6r5b_01aaba_odBoxOk 4
      ⟨901, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_42 :
    b6r5b_01aaba_odBoxOk 4
      ⟨917, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_43 :
    b6r5b_01aaba_odBoxOk 4
      ⟨933, 949, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_44 :
    b6r5b_01aaba_odBoxOk 4
      ⟨949, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_45 :
    b6r5b_01aaba_odBoxOk 4
      ⟨965, 981, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_46 :
    b6r5b_01aaba_odBoxOk 4
      ⟨981, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_47 :
    b6r5b_01aaba_odBoxOk 4
      ⟨997, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_48 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1013, 1029, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_49 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1029, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_50 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1045, 1061, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_51 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1061, 1077, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_52 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1077, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_53 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1093, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_54 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1109, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_55 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1125, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_56 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1141, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_57 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_58 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_59 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1189, 1205, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_60 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1205, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_61 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1221, 1237, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_62 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1237, 1253, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_63 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1253, 1269, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_64 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1269, 1285, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_65 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1285, 1301, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_66 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1301, 1309, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_67 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1309, 1317, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_68 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1317, 1325, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_69 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1325, 1333, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_70 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1333, 1341, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_71 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1341, 1349, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_72 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1349, 1357, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_73 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1357, 1365, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_74 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1365, 1373, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_75 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1373, 1381, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_76 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1381, 1389, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_77 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1389, 1397, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_78 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1397, 1405, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_79 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1405, 1413, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_80 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1413, 1421, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_81 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1421, 1429, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_82 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1429, 1437, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_83 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1437, 1445, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_84 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1445, 1453, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_85 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_86 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1461, 1477, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_87 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1477, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_88 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1493, 1509, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_89 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1509, 1525, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_90 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1525, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_91 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1541, 1557, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_92 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1557, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_93 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1573, 1589, 128, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_94 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1589, 1605, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_95 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1605, 1637, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_96 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1637, 1669, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_97 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1669, 1701, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_98 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1701, 1733, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_99 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1733, 1765, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_100 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1765, 1797, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_101 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1797, 1829, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_102 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1829, 1861, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_103 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1861, 1893, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_104 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1893, 1925, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_105 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1925, 1989, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_106 :
    b6r5b_01aaba_odBoxOk 4
      ⟨1989, 2053, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_107 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2053, 2117, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_108 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2117, 2181, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_109 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2181, 2245, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_110 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2245, 2309, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_111 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2309, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_112 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_113 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2437, 2501, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_114 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2501, 2565, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_115 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2565, 2629, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_116 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2629, 2693, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_117 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2693, 2821, 128, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_118 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2821, 2949, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_119 :
    b6r5b_01aaba_odBoxOk 4
      ⟨2949, 3077, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_120 :
    b6r5b_01aaba_odBoxOk 4
      ⟨3077, 3205, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_121 :
    b6r5b_01aaba_odBoxOk 4
      ⟨3205, 3333, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_122 :
    b6r5b_01aaba_odBoxOk 4
      ⟨3333, 3461, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_123 :
    b6r5b_01aaba_odBoxOk 4
      ⟨3461, 3589, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_124 :
    b6r5b_01aaba_odBoxOk 4
      ⟨3589, 3717, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_125 :
    b6r5b_01aaba_odBoxOk 4
      ⟨3717, 3845, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_126 :
    b6r5b_01aaba_odBoxOk 4
      ⟨3845, 3973, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_127 :
    b6r5b_01aaba_odBoxOk 4
      ⟨3973, 4101, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_128 :
    b6r5b_01aaba_odBoxOk 4
      ⟨4101, 4229, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_129 :
    b6r5b_01aaba_odBoxOk 4
      ⟨4229, 4485, 128, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_130 :
    b6r5b_01aaba_odBoxOk 4
      ⟨4485, 4741, 128, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_131 :
    b6r5b_01aaba_odBoxOk 4
      ⟨4741, 4997, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_132 :
    b6r5b_01aaba_odBoxOk 4
      ⟨4997, 5253, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_133 :
    b6r5b_01aaba_odBoxOk 4
      ⟨5253, 5509, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_134 :
    b6r5b_01aaba_odBoxOk 4
      ⟨5509, 5765, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_135 :
    b6r5b_01aaba_odBoxOk 4
      ⟨11530, 11909, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_136 :
    b6r5b_01aaba_odBoxOk 4
      ⟨11909, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aaba_pPos b6r5b_01aaba_pNeg b6r5b_01aaba_pPosCol b6r5b_01aaba_pNegCol
      82832 82839 223952 223968 160000 4
      48 1
      1205 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aaba_pPos b6r5b_01aaba_pNeg b6r5b_01aaba_pPosCol b6r5b_01aaba_pNegCol
      82832 82839 223952 223968 160000 4
      48 1
      5 1 (b6r5b_01aaba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_59 <|
  hr
private theorem b6r5b_01aaba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aaba_pPos b6r5b_01aaba_pNeg b6r5b_01aaba_pPosCol b6r5b_01aaba_pNegCol
      82832 82839 223952 223968 160000 4
      48 1
      3077 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aaba_pPos b6r5b_01aaba_pNeg b6r5b_01aaba_pPosCol b6r5b_01aaba_pNegCol
      82832 82839 223952 223968 160000 4
      48 1
      1205 128 (b6r5b_01aaba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_119 <|
  hr
private theorem b6r5b_01aaba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aaba_pPos b6r5b_01aaba_pNeg b6r5b_01aaba_pPosCol b6r5b_01aaba_pNegCol
      82832 82839 223952 223968 160000 4
      48 1
      3077 128 b6r5b_01aaba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aaba_od4_136 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5b_01aaba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aaba_pPos b6r5b_01aaba_pNeg b6r5b_01aaba_pPosCol b6r5b_01aaba_pNegCol
      82832 82839 223952 223968 160000 4
      48 1
      5 1 b6r5b_01aaba_od4_boxes = true :=
  b6r5b_01aaba_od4_ok_s0 <|
  b6r5b_01aaba_od4_ok_s1 <|
  b6r5b_01aaba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
