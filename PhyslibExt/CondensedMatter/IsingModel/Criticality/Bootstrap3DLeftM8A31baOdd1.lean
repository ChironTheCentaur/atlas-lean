/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A31baCore

/-!
# Mixed Odd Chunk 1 for `[0.516,0.517]x[1.2775,1.27875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m8a_31ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_31ba_od1_0 :
    m8a_31ba_odBoxOk 1
      ⟨256, 257, 128, 46, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_1 :
    m8a_31ba_odBoxOk 1
      ⟨257, 259, 128, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_2 :
    m8a_31ba_odBoxOk 1
      ⟨259, 261, 128, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_3 :
    m8a_31ba_odBoxOk 1
      ⟨261, 265, 128, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_4 :
    m8a_31ba_odBoxOk 1
      ⟨265, 269, 128, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_5 :
    m8a_31ba_odBoxOk 1
      ⟨269, 273, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_6 :
    m8a_31ba_odBoxOk 1
      ⟨273, 277, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_7 :
    m8a_31ba_odBoxOk 1
      ⟨277, 281, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_8 :
    m8a_31ba_odBoxOk 1
      ⟨281, 285, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_9 :
    m8a_31ba_odBoxOk 1
      ⟨285, 293, 128, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_10 :
    m8a_31ba_odBoxOk 1
      ⟨293, 301, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_11 :
    m8a_31ba_odBoxOk 1
      ⟨301, 309, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_12 :
    m8a_31ba_odBoxOk 1
      ⟨309, 317, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_13 :
    m8a_31ba_odBoxOk 1
      ⟨317, 325, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_14 :
    m8a_31ba_odBoxOk 1
      ⟨325, 329, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_15 :
    m8a_31ba_odBoxOk 1
      ⟨329, 333, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_16 :
    m8a_31ba_odBoxOk 1
      ⟨333, 341, 128, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_17 :
    m8a_31ba_odBoxOk 1
      ⟨341, 349, 128, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_18 :
    m8a_31ba_odBoxOk 1
      ⟨349, 357, 128, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_19 :
    m8a_31ba_odBoxOk 1
      ⟨357, 365, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_20 :
    m8a_31ba_odBoxOk 1
      ⟨365, 373, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_21 :
    m8a_31ba_odBoxOk 1
      ⟨373, 381, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_22 :
    m8a_31ba_odBoxOk 1
      ⟨381, 389, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_23 :
    m8a_31ba_odBoxOk 1
      ⟨389, 397, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_24 :
    m8a_31ba_odBoxOk 1
      ⟨397, 405, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_25 :
    m8a_31ba_odBoxOk 1
      ⟨405, 413, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_26 :
    m8a_31ba_odBoxOk 1
      ⟨413, 421, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_27 :
    m8a_31ba_odBoxOk 1
      ⟨421, 429, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_28 :
    m8a_31ba_odBoxOk 1
      ⟨429, 437, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_29 :
    m8a_31ba_odBoxOk 1
      ⟨437, 453, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_30 :
    m8a_31ba_odBoxOk 1
      ⟨453, 469, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_31 :
    m8a_31ba_odBoxOk 1
      ⟨469, 485, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_32 :
    m8a_31ba_odBoxOk 1
      ⟨485, 501, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_33 :
    m8a_31ba_odBoxOk 1
      ⟨501, 517, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_34 :
    m8a_31ba_odBoxOk 1
      ⟨517, 533, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_35 :
    m8a_31ba_odBoxOk 1
      ⟨533, 549, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_36 :
    m8a_31ba_odBoxOk 1
      ⟨549, 565, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_37 :
    m8a_31ba_odBoxOk 1
      ⟨565, 581, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_38 :
    m8a_31ba_odBoxOk 1
      ⟨581, 597, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_39 :
    m8a_31ba_odBoxOk 1
      ⟨597, 613, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_40 :
    m8a_31ba_odBoxOk 1
      ⟨613, 629, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_41 :
    m8a_31ba_odBoxOk 1
      ⟨629, 645, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_42 :
    m8a_31ba_odBoxOk 1
      ⟨645, 661, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_43 :
    m8a_31ba_odBoxOk 1
      ⟨661, 677, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_44 :
    m8a_31ba_odBoxOk 1
      ⟨677, 693, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_45 :
    m8a_31ba_odBoxOk 1
      ⟨693, 709, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_46 :
    m8a_31ba_odBoxOk 1
      ⟨709, 725, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_47 :
    m8a_31ba_odBoxOk 1
      ⟨725, 741, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_48 :
    m8a_31ba_odBoxOk 1
      ⟨741, 757, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_49 :
    m8a_31ba_odBoxOk 1
      ⟨757, 773, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_50 :
    m8a_31ba_odBoxOk 1
      ⟨773, 789, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_51 :
    m8a_31ba_odBoxOk 1
      ⟨789, 805, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_52 :
    m8a_31ba_odBoxOk 1
      ⟨805, 821, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_53 :
    m8a_31ba_odBoxOk 1
      ⟨821, 837, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_54 :
    m8a_31ba_odBoxOk 1
      ⟨837, 853, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_55 :
    m8a_31ba_odBoxOk 1
      ⟨853, 869, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_56 :
    m8a_31ba_odBoxOk 1
      ⟨869, 885, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_57 :
    m8a_31ba_odBoxOk 1
      ⟨885, 901, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_58 :
    m8a_31ba_odBoxOk 1
      ⟨901, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_59 :
    m8a_31ba_odBoxOk 1
      ⟨917, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_60 :
    m8a_31ba_odBoxOk 1
      ⟨933, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_61 :
    m8a_31ba_odBoxOk 1
      ⟨949, 965, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_62 :
    m8a_31ba_odBoxOk 1
      ⟨965, 981, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_63 :
    m8a_31ba_odBoxOk 1
      ⟨981, 989, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_64 :
    m8a_31ba_odBoxOk 1
      ⟨989, 997, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_65 :
    m8a_31ba_odBoxOk 1
      ⟨997, 1005, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_66 :
    m8a_31ba_odBoxOk 1
      ⟨1005, 1013, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_67 :
    m8a_31ba_odBoxOk 1
      ⟨1013, 1021, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_68 :
    m8a_31ba_odBoxOk 1
      ⟨1021, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_69 :
    m8a_31ba_odBoxOk 1
      ⟨1029, 1037, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_70 :
    m8a_31ba_odBoxOk 1
      ⟨1037, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_71 :
    m8a_31ba_odBoxOk 1
      ⟨1045, 1061, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_72 :
    m8a_31ba_odBoxOk 1
      ⟨1061, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_73 :
    m8a_31ba_odBoxOk 1
      ⟨1077, 1093, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_74 :
    m8a_31ba_odBoxOk 1
      ⟨1093, 1109, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_75 :
    m8a_31ba_odBoxOk 1
      ⟨1109, 1125, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_76 :
    m8a_31ba_odBoxOk 1
      ⟨1125, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_77 :
    m8a_31ba_odBoxOk 1
      ⟨1141, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_78 :
    m8a_31ba_odBoxOk 1
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_79 :
    m8a_31ba_odBoxOk 1
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_80 :
    m8a_31ba_odBoxOk 1
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_81 :
    m8a_31ba_odBoxOk 1
      ⟨1205, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_82 :
    m8a_31ba_odBoxOk 1
      ⟨1221, 1237, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_83 :
    m8a_31ba_odBoxOk 1
      ⟨1237, 1253, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_84 :
    m8a_31ba_odBoxOk 1
      ⟨1253, 1269, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_85 :
    m8a_31ba_odBoxOk 1
      ⟨1269, 1285, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_86 :
    m8a_31ba_odBoxOk 1
      ⟨1285, 1317, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_87 :
    m8a_31ba_odBoxOk 1
      ⟨1317, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_88 :
    m8a_31ba_odBoxOk 1
      ⟨1349, 1381, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_89 :
    m8a_31ba_odBoxOk 1
      ⟨1381, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_90 :
    m8a_31ba_odBoxOk 1
      ⟨1413, 1445, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_91 :
    m8a_31ba_odBoxOk 1
      ⟨1445, 1477, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_92 :
    m8a_31ba_odBoxOk 1
      ⟨1477, 1509, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_93 :
    m8a_31ba_odBoxOk 1
      ⟨1509, 1541, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_94 :
    m8a_31ba_odBoxOk 1
      ⟨1541, 1573, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_95 :
    m8a_31ba_odBoxOk 1
      ⟨1573, 1605, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_96 :
    m8a_31ba_odBoxOk 1
      ⟨1605, 1637, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_97 :
    m8a_31ba_odBoxOk 1
      ⟨1637, 1669, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_98 :
    m8a_31ba_odBoxOk 1
      ⟨1669, 1701, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_99 :
    m8a_31ba_odBoxOk 1
      ⟨1701, 1765, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_100 :
    m8a_31ba_odBoxOk 1
      ⟨1765, 1829, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_101 :
    m8a_31ba_odBoxOk 1
      ⟨1829, 1893, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_102 :
    m8a_31ba_odBoxOk 1
      ⟨1893, 1957, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_103 :
    m8a_31ba_odBoxOk 1
      ⟨1957, 2021, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_104 :
    m8a_31ba_odBoxOk 1
      ⟨2021, 2085, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_105 :
    m8a_31ba_odBoxOk 1
      ⟨2085, 2149, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_106 :
    m8a_31ba_odBoxOk 1
      ⟨2149, 2213, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_107 :
    m8a_31ba_odBoxOk 1
      ⟨2213, 2277, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_108 :
    m8a_31ba_odBoxOk 1
      ⟨2277, 2341, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_109 :
    m8a_31ba_odBoxOk 1
      ⟨2341, 2405, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_110 :
    m8a_31ba_odBoxOk 1
      ⟨2405, 2469, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_111 :
    m8a_31ba_odBoxOk 1
      ⟨2469, 2533, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_112 :
    m8a_31ba_odBoxOk 1
      ⟨2533, 2597, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_113 :
    m8a_31ba_odBoxOk 1
      ⟨2597, 2725, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_114 :
    m8a_31ba_odBoxOk 1
      ⟨2725, 2853, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_115 :
    m8a_31ba_odBoxOk 1
      ⟨2853, 2981, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_116 :
    m8a_31ba_odBoxOk 1
      ⟨2981, 3109, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_117 :
    m8a_31ba_odBoxOk 1
      ⟨3109, 3237, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_118 :
    m8a_31ba_odBoxOk 1
      ⟨3237, 3365, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_119 :
    m8a_31ba_odBoxOk 1
      ⟨3365, 3493, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_120 :
    m8a_31ba_odBoxOk 1
      ⟨3493, 3621, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_121 :
    m8a_31ba_odBoxOk 1
      ⟨3621, 3749, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_122 :
    m8a_31ba_odBoxOk 1
      ⟨3749, 3877, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_123 :
    m8a_31ba_odBoxOk 1
      ⟨3877, 4005, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_124 :
    m8a_31ba_odBoxOk 1
      ⟨4005, 4133, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_125 :
    m8a_31ba_odBoxOk 1
      ⟨4133, 4261, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_126 :
    m8a_31ba_odBoxOk 1
      ⟨4261, 4389, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_127 :
    m8a_31ba_odBoxOk 1
      ⟨4389, 4645, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_128 :
    m8a_31ba_odBoxOk 1
      ⟨4645, 4901, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_129 :
    m8a_31ba_odBoxOk 1
      ⟨4901, 5157, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_130 :
    m8a_31ba_odBoxOk 1
      ⟨5157, 5413, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_131 :
    m8a_31ba_odBoxOk 1
      ⟨5413, 5669, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_132 :
    m8a_31ba_odBoxOk 1
      ⟨11338, 11813, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_133 :
    m8a_31ba_odBoxOk 1
      ⟨11813, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 1
      48 1
      933 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 1
      48 1
      2 1 (m8a_31ba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_59 <|
  hr
private theorem m8a_31ba_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 1
      48 1
      3493 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 1
      48 1
      933 128 (m8a_31ba_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_119 <|
  hr
private theorem m8a_31ba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 1
      48 1
      3493 128 m8a_31ba_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od1_133 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_31ba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 1
      48 1
      2 1 m8a_31ba_od1_boxes = true :=
  m8a_31ba_od1_ok_s0 <|
  m8a_31ba_od1_ok_s1 <|
  m8a_31ba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
