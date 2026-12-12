/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.5184]x[1.345,1.3475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b4_05ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_05ab_od4_0 :
    b4_05ab_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_1 :
    b4_05ab_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_2 :
    b4_05ab_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_3 :
    b4_05ab_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_4 :
    b4_05ab_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_5 :
    b4_05ab_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_6 :
    b4_05ab_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_7 :
    b4_05ab_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_8 :
    b4_05ab_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_9 :
    b4_05ab_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_10 :
    b4_05ab_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_11 :
    b4_05ab_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_12 :
    b4_05ab_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_13 :
    b4_05ab_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_14 :
    b4_05ab_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_15 :
    b4_05ab_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_16 :
    b4_05ab_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_17 :
    b4_05ab_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_18 :
    b4_05ab_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_19 :
    b4_05ab_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_20 :
    b4_05ab_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_21 :
    b4_05ab_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_22 :
    b4_05ab_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_23 :
    b4_05ab_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_24 :
    b4_05ab_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_25 :
    b4_05ab_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_26 :
    b4_05ab_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_27 :
    b4_05ab_odBoxOk 4
      ⟨781, 782, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_28 :
    b4_05ab_odBoxOk 4
      ⟨782, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_29 :
    b4_05ab_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_30 :
    b4_05ab_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_31 :
    b4_05ab_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_32 :
    b4_05ab_odBoxOk 4
      ⟨786, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_33 :
    b4_05ab_odBoxOk 4
      ⟨787, 788, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_34 :
    b4_05ab_odBoxOk 4
      ⟨788, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_35 :
    b4_05ab_odBoxOk 4
      ⟨789, 791, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_36 :
    b4_05ab_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_37 :
    b4_05ab_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_38 :
    b4_05ab_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_39 :
    b4_05ab_odBoxOk 4
      ⟨797, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_40 :
    b4_05ab_odBoxOk 4
      ⟨799, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_41 :
    b4_05ab_odBoxOk 4
      ⟨801, 805, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_42 :
    b4_05ab_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_43 :
    b4_05ab_odBoxOk 4
      ⟨809, 813, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_44 :
    b4_05ab_odBoxOk 4
      ⟨813, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_45 :
    b4_05ab_odBoxOk 4
      ⟨817, 821, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_46 :
    b4_05ab_odBoxOk 4
      ⟨821, 825, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_47 :
    b4_05ab_odBoxOk 4
      ⟨825, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_48 :
    b4_05ab_odBoxOk 4
      ⟨829, 833, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_49 :
    b4_05ab_odBoxOk 4
      ⟨833, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_50 :
    b4_05ab_odBoxOk 4
      ⟨837, 845, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_51 :
    b4_05ab_odBoxOk 4
      ⟨845, 853, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_52 :
    b4_05ab_odBoxOk 4
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_53 :
    b4_05ab_odBoxOk 4
      ⟨861, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_54 :
    b4_05ab_odBoxOk 4
      ⟨869, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_55 :
    b4_05ab_odBoxOk 4
      ⟨877, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_56 :
    b4_05ab_odBoxOk 4
      ⟨885, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_57 :
    b4_05ab_odBoxOk 4
      ⟨893, 901, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_58 :
    b4_05ab_odBoxOk 4
      ⟨901, 909, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_59 :
    b4_05ab_odBoxOk 4
      ⟨909, 917, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_60 :
    b4_05ab_odBoxOk 4
      ⟨917, 925, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_61 :
    b4_05ab_odBoxOk 4
      ⟨925, 933, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_62 :
    b4_05ab_odBoxOk 4
      ⟨933, 941, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_63 :
    b4_05ab_odBoxOk 4
      ⟨941, 949, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_64 :
    b4_05ab_odBoxOk 4
      ⟨949, 957, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_65 :
    b4_05ab_odBoxOk 4
      ⟨957, 965, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_66 :
    b4_05ab_odBoxOk 4
      ⟨965, 973, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_67 :
    b4_05ab_odBoxOk 4
      ⟨973, 981, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_68 :
    b4_05ab_odBoxOk 4
      ⟨981, 997, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_69 :
    b4_05ab_odBoxOk 4
      ⟨997, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_70 :
    b4_05ab_odBoxOk 4
      ⟨1013, 1029, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_71 :
    b4_05ab_odBoxOk 4
      ⟨1029, 1045, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_72 :
    b4_05ab_odBoxOk 4
      ⟨1045, 1061, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_73 :
    b4_05ab_odBoxOk 4
      ⟨1061, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_74 :
    b4_05ab_odBoxOk 4
      ⟨1077, 1093, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_75 :
    b4_05ab_odBoxOk 4
      ⟨1093, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_76 :
    b4_05ab_odBoxOk 4
      ⟨1109, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_77 :
    b4_05ab_odBoxOk 4
      ⟨1125, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_78 :
    b4_05ab_odBoxOk 4
      ⟨1141, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_79 :
    b4_05ab_odBoxOk 4
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_80 :
    b4_05ab_odBoxOk 4
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_81 :
    b4_05ab_odBoxOk 4
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_82 :
    b4_05ab_odBoxOk 4
      ⟨1205, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_83 :
    b4_05ab_odBoxOk 4
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_84 :
    b4_05ab_odBoxOk 4
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_85 :
    b4_05ab_odBoxOk 4
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_86 :
    b4_05ab_odBoxOk 4
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_87 :
    b4_05ab_odBoxOk 4
      ⟨1285, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_88 :
    b4_05ab_odBoxOk 4
      ⟨1301, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_89 :
    b4_05ab_odBoxOk 4
      ⟨1317, 1333, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_90 :
    b4_05ab_odBoxOk 4
      ⟨1333, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_91 :
    b4_05ab_odBoxOk 4
      ⟨1349, 1365, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_92 :
    b4_05ab_odBoxOk 4
      ⟨1365, 1381, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_93 :
    b4_05ab_odBoxOk 4
      ⟨1381, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_94 :
    b4_05ab_odBoxOk 4
      ⟨1397, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_95 :
    b4_05ab_odBoxOk 4
      ⟨1413, 1429, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_96 :
    b4_05ab_odBoxOk 4
      ⟨1429, 1445, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_97 :
    b4_05ab_odBoxOk 4
      ⟨1445, 1461, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_98 :
    b4_05ab_odBoxOk 4
      ⟨1461, 1477, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_99 :
    b4_05ab_odBoxOk 4
      ⟨1477, 1493, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_100 :
    b4_05ab_odBoxOk 4
      ⟨1493, 1509, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_101 :
    b4_05ab_odBoxOk 4
      ⟨1509, 1525, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_102 :
    b4_05ab_odBoxOk 4
      ⟨1525, 1541, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_103 :
    b4_05ab_odBoxOk 4
      ⟨1541, 1557, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_104 :
    b4_05ab_odBoxOk 4
      ⟨1557, 1573, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_105 :
    b4_05ab_odBoxOk 4
      ⟨1573, 1589, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_106 :
    b4_05ab_odBoxOk 4
      ⟨1589, 1605, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_107 :
    b4_05ab_odBoxOk 4
      ⟨1605, 1637, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_108 :
    b4_05ab_odBoxOk 4
      ⟨1637, 1669, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_109 :
    b4_05ab_odBoxOk 4
      ⟨1669, 1701, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_110 :
    b4_05ab_odBoxOk 4
      ⟨1701, 1733, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_111 :
    b4_05ab_odBoxOk 4
      ⟨1733, 1765, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_112 :
    b4_05ab_odBoxOk 4
      ⟨1765, 1797, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_113 :
    b4_05ab_odBoxOk 4
      ⟨1797, 1829, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_114 :
    b4_05ab_odBoxOk 4
      ⟨1829, 1861, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_115 :
    b4_05ab_odBoxOk 4
      ⟨1861, 1893, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_116 :
    b4_05ab_odBoxOk 4
      ⟨1893, 1925, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_117 :
    b4_05ab_odBoxOk 4
      ⟨1925, 1957, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_118 :
    b4_05ab_odBoxOk 4
      ⟨1957, 1989, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_119 :
    b4_05ab_odBoxOk 4
      ⟨1989, 2021, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_120 :
    b4_05ab_odBoxOk 4
      ⟨2021, 2053, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_121 :
    b4_05ab_odBoxOk 4
      ⟨2053, 2085, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_122 :
    b4_05ab_odBoxOk 4
      ⟨2085, 2117, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_123 :
    b4_05ab_odBoxOk 4
      ⟨2117, 2149, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_124 :
    b4_05ab_odBoxOk 4
      ⟨2149, 2213, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_125 :
    b4_05ab_odBoxOk 4
      ⟨2213, 2277, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_126 :
    b4_05ab_odBoxOk 4
      ⟨2277, 2341, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_127 :
    b4_05ab_odBoxOk 4
      ⟨2341, 2405, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_128 :
    b4_05ab_odBoxOk 4
      ⟨2405, 2469, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_129 :
    b4_05ab_odBoxOk 4
      ⟨2469, 2533, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_130 :
    b4_05ab_odBoxOk 4
      ⟨2533, 2597, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_131 :
    b4_05ab_odBoxOk 4
      ⟨2597, 2661, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_132 :
    b4_05ab_odBoxOk 4
      ⟨2661, 2725, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_133 :
    b4_05ab_odBoxOk 4
      ⟨2725, 2789, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_134 :
    b4_05ab_odBoxOk 4
      ⟨2789, 2853, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_135 :
    b4_05ab_odBoxOk 4
      ⟨2853, 2917, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_136 :
    b4_05ab_odBoxOk 4
      ⟨2917, 2981, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_137 :
    b4_05ab_odBoxOk 4
      ⟨2981, 3045, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_138 :
    b4_05ab_odBoxOk 4
      ⟨3045, 3109, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_139 :
    b4_05ab_odBoxOk 4
      ⟨3109, 3237, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_140 :
    b4_05ab_odBoxOk 4
      ⟨3237, 3365, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_141 :
    b4_05ab_odBoxOk 4
      ⟨3365, 3493, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_142 :
    b4_05ab_odBoxOk 4
      ⟨3493, 3621, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_143 :
    b4_05ab_odBoxOk 4
      ⟨3621, 3749, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_144 :
    b4_05ab_odBoxOk 4
      ⟨3749, 3877, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_145 :
    b4_05ab_odBoxOk 4
      ⟨3877, 4005, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_146 :
    b4_05ab_odBoxOk 4
      ⟨4005, 4133, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_147 :
    b4_05ab_odBoxOk 4
      ⟨4133, 4261, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_148 :
    b4_05ab_odBoxOk 4
      ⟨4261, 4389, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_149 :
    b4_05ab_odBoxOk 4
      ⟨4389, 4517, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_150 :
    b4_05ab_odBoxOk 4
      ⟨4517, 4645, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_151 :
    b4_05ab_odBoxOk 4
      ⟨4645, 4773, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_152 :
    b4_05ab_odBoxOk 4
      ⟨4773, 4901, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_153 :
    b4_05ab_odBoxOk 4
      ⟨4901, 5157, 128, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_154 :
    b4_05ab_odBoxOk 4
      ⟨5157, 5413, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_155 :
    b4_05ab_odBoxOk 4
      ⟨5413, 5669, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_156 :
    b4_05ab_odBoxOk 4
      ⟨11338, 11813, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_157 :
    b4_05ab_odBoxOk 4
      ⟨11813, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_pPos b4_05ab_pNeg b4_05ab_pPosCol b4_05ab_pNegCol
      5177 5184 13450 13475 10000 4
      48 1
      917 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_pPos b4_05ab_pNeg b4_05ab_pPosCol b4_05ab_pNegCol
      5177 5184 13450 13475 10000 4
      48 1
      5 1 (b4_05ab_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_59 <|
  hr
private theorem b4_05ab_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_pPos b4_05ab_pNeg b4_05ab_pPosCol b4_05ab_pNegCol
      5177 5184 13450 13475 10000 4
      48 1
      2021 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_pPos b4_05ab_pNeg b4_05ab_pPosCol b4_05ab_pNegCol
      5177 5184 13450 13475 10000 4
      48 1
      917 128 (b4_05ab_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_119 <|
  hr
private theorem b4_05ab_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_pPos b4_05ab_pNeg b4_05ab_pPosCol b4_05ab_pNegCol
      5177 5184 13450 13475 10000 4
      48 1
      2021 128 b4_05ab_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od4_157 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_05ab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_pPos b4_05ab_pNeg b4_05ab_pPosCol b4_05ab_pNegCol
      5177 5184 13450 13475 10000 4
      48 1
      5 1 b4_05ab_od4_boxes = true :=
  b4_05ab_od4_ok_s0 <|
  b4_05ab_od4_ok_s1 <|
  b4_05ab_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
