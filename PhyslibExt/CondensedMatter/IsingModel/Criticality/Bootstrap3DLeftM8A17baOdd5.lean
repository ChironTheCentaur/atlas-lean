/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A17baCore

/-!
# Mixed Odd Chunk 5 for `[0.516,0.517]x[1.2075,1.20875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m8a_17ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_17ba_od5_0 :
    m8a_17ba_odBoxOk 5
      ⟨48, 49, 8, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_1 :
    m8a_17ba_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_2 :
    m8a_17ba_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_3 :
    m8a_17ba_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_4 :
    m8a_17ba_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_5 :
    m8a_17ba_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_6 :
    m8a_17ba_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_7 :
    m8a_17ba_odBoxOk 5
      ⟨204, 205, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_8 :
    m8a_17ba_odBoxOk 5
      ⟨410, 411, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_9 :
    m8a_17ba_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_10 :
    m8a_17ba_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_11 :
    m8a_17ba_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_12 :
    m8a_17ba_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_13 :
    m8a_17ba_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_14 :
    m8a_17ba_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_15 :
    m8a_17ba_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_16 :
    m8a_17ba_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_17 :
    m8a_17ba_odBoxOk 5
      ⟨419, 421, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_18 :
    m8a_17ba_odBoxOk 5
      ⟨421, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_19 :
    m8a_17ba_odBoxOk 5
      ⟨423, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_20 :
    m8a_17ba_odBoxOk 5
      ⟨425, 427, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_21 :
    m8a_17ba_odBoxOk 5
      ⟨427, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_22 :
    m8a_17ba_odBoxOk 5
      ⟨429, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_23 :
    m8a_17ba_odBoxOk 5
      ⟨431, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_24 :
    m8a_17ba_odBoxOk 5
      ⟨433, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_25 :
    m8a_17ba_odBoxOk 5
      ⟨437, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_26 :
    m8a_17ba_odBoxOk 5
      ⟨441, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_27 :
    m8a_17ba_odBoxOk 5
      ⟨445, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_28 :
    m8a_17ba_odBoxOk 5
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_29 :
    m8a_17ba_odBoxOk 5
      ⟨453, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_30 :
    m8a_17ba_odBoxOk 5
      ⟨457, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_31 :
    m8a_17ba_odBoxOk 5
      ⟨461, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_32 :
    m8a_17ba_odBoxOk 5
      ⟨465, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_33 :
    m8a_17ba_odBoxOk 5
      ⟨469, 473, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_34 :
    m8a_17ba_odBoxOk 5
      ⟨473, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_35 :
    m8a_17ba_odBoxOk 5
      ⟨477, 481, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_36 :
    m8a_17ba_odBoxOk 5
      ⟨481, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_37 :
    m8a_17ba_odBoxOk 5
      ⟨485, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_38 :
    m8a_17ba_odBoxOk 5
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_39 :
    m8a_17ba_odBoxOk 5
      ⟨493, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_40 :
    m8a_17ba_odBoxOk 5
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_41 :
    m8a_17ba_odBoxOk 5
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_42 :
    m8a_17ba_odBoxOk 5
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_43 :
    m8a_17ba_odBoxOk 5
      ⟨509, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_44 :
    m8a_17ba_odBoxOk 5
      ⟨513, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_45 :
    m8a_17ba_odBoxOk 5
      ⟨517, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_46 :
    m8a_17ba_odBoxOk 5
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_47 :
    m8a_17ba_odBoxOk 5
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_48 :
    m8a_17ba_odBoxOk 5
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_49 :
    m8a_17ba_odBoxOk 5
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_50 :
    m8a_17ba_odBoxOk 5
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_51 :
    m8a_17ba_odBoxOk 5
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_52 :
    m8a_17ba_odBoxOk 5
      ⟨545, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_53 :
    m8a_17ba_odBoxOk 5
      ⟨549, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_54 :
    m8a_17ba_odBoxOk 5
      ⟨553, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_55 :
    m8a_17ba_odBoxOk 5
      ⟨557, 561, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_56 :
    m8a_17ba_odBoxOk 5
      ⟨561, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_57 :
    m8a_17ba_odBoxOk 5
      ⟨565, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_58 :
    m8a_17ba_odBoxOk 5
      ⟨569, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_59 :
    m8a_17ba_odBoxOk 5
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_60 :
    m8a_17ba_odBoxOk 5
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_61 :
    m8a_17ba_odBoxOk 5
      ⟨581, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_62 :
    m8a_17ba_odBoxOk 5
      ⟨585, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_63 :
    m8a_17ba_odBoxOk 5
      ⟨589, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_64 :
    m8a_17ba_odBoxOk 5
      ⟨593, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_65 :
    m8a_17ba_odBoxOk 5
      ⟨597, 605, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_66 :
    m8a_17ba_odBoxOk 5
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_67 :
    m8a_17ba_odBoxOk 5
      ⟨613, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_68 :
    m8a_17ba_odBoxOk 5
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_69 :
    m8a_17ba_odBoxOk 5
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_70 :
    m8a_17ba_odBoxOk 5
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_71 :
    m8a_17ba_odBoxOk 5
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_72 :
    m8a_17ba_odBoxOk 5
      ⟨653, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_73 :
    m8a_17ba_odBoxOk 5
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_74 :
    m8a_17ba_odBoxOk 5
      ⟨669, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_75 :
    m8a_17ba_odBoxOk 5
      ⟨677, 685, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_76 :
    m8a_17ba_odBoxOk 5
      ⟨685, 693, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_77 :
    m8a_17ba_odBoxOk 5
      ⟨693, 701, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_78 :
    m8a_17ba_odBoxOk 5
      ⟨701, 709, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_79 :
    m8a_17ba_odBoxOk 5
      ⟨709, 725, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_80 :
    m8a_17ba_odBoxOk 5
      ⟨725, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_81 :
    m8a_17ba_odBoxOk 5
      ⟨741, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_82 :
    m8a_17ba_odBoxOk 5
      ⟨757, 773, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_83 :
    m8a_17ba_odBoxOk 5
      ⟨773, 789, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_84 :
    m8a_17ba_odBoxOk 5
      ⟨789, 805, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_85 :
    m8a_17ba_odBoxOk 5
      ⟨805, 821, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_86 :
    m8a_17ba_odBoxOk 5
      ⟨821, 837, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_87 :
    m8a_17ba_odBoxOk 5
      ⟨837, 853, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_88 :
    m8a_17ba_odBoxOk 5
      ⟨853, 869, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_89 :
    m8a_17ba_odBoxOk 5
      ⟨869, 885, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_90 :
    m8a_17ba_odBoxOk 5
      ⟨885, 901, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_91 :
    m8a_17ba_odBoxOk 5
      ⟨901, 917, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_92 :
    m8a_17ba_odBoxOk 5
      ⟨917, 949, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_93 :
    m8a_17ba_odBoxOk 5
      ⟨949, 981, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_94 :
    m8a_17ba_odBoxOk 5
      ⟨981, 1013, 64, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_95 :
    m8a_17ba_odBoxOk 5
      ⟨1013, 1045, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_96 :
    m8a_17ba_odBoxOk 5
      ⟨1045, 1077, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_97 :
    m8a_17ba_odBoxOk 5
      ⟨1077, 1109, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_98 :
    m8a_17ba_odBoxOk 5
      ⟨1109, 1141, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_99 :
    m8a_17ba_odBoxOk 5
      ⟨1141, 1173, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_100 :
    m8a_17ba_odBoxOk 5
      ⟨1173, 1205, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_101 :
    m8a_17ba_odBoxOk 5
      ⟨1205, 1237, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_102 :
    m8a_17ba_odBoxOk 5
      ⟨1237, 1269, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_103 :
    m8a_17ba_odBoxOk 5
      ⟨1269, 1301, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_104 :
    m8a_17ba_odBoxOk 5
      ⟨1301, 1333, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_105 :
    m8a_17ba_odBoxOk 5
      ⟨1333, 1397, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_106 :
    m8a_17ba_odBoxOk 5
      ⟨1397, 1461, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_107 :
    m8a_17ba_odBoxOk 5
      ⟨1461, 1525, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_108 :
    m8a_17ba_odBoxOk 5
      ⟨1525, 1589, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_109 :
    m8a_17ba_odBoxOk 5
      ⟨1589, 1653, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_110 :
    m8a_17ba_odBoxOk 5
      ⟨1653, 1717, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_111 :
    m8a_17ba_odBoxOk 5
      ⟨1717, 1781, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_112 :
    m8a_17ba_odBoxOk 5
      ⟨1781, 1845, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_113 :
    m8a_17ba_odBoxOk 5
      ⟨1845, 1909, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_114 :
    m8a_17ba_odBoxOk 5
      ⟨1909, 1973, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_115 :
    m8a_17ba_odBoxOk 5
      ⟨1973, 2037, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_116 :
    m8a_17ba_odBoxOk 5
      ⟨2037, 2101, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_117 :
    m8a_17ba_odBoxOk 5
      ⟨2101, 2165, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_118 :
    m8a_17ba_odBoxOk 5
      ⟨2165, 2229, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_119 :
    m8a_17ba_odBoxOk 5
      ⟨2229, 2357, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_120 :
    m8a_17ba_odBoxOk 5
      ⟨2357, 2485, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_121 :
    m8a_17ba_odBoxOk 5
      ⟨2485, 2613, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_122 :
    m8a_17ba_odBoxOk 5
      ⟨2613, 2741, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_123 :
    m8a_17ba_odBoxOk 5
      ⟨2741, 2869, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_124 :
    m8a_17ba_odBoxOk 5
      ⟨5738, 5941, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_125 :
    m8a_17ba_odBoxOk 5
      ⟨5941, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_17ba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_17ba_pPos m8a_17ba_pNeg m8a_17ba_pPosCol m8a_17ba_pNegCol
      2064 2068 4830 4835 4000 5
      48 1
      577 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_17ba_pPos m8a_17ba_pNeg m8a_17ba_pPosCol m8a_17ba_pNegCol
      2064 2068 4830 4835 4000 5
      48 1
      6 1 (m8a_17ba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_59 <|
  hr
private theorem m8a_17ba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_17ba_pPos m8a_17ba_pNeg m8a_17ba_pPosCol m8a_17ba_pNegCol
      2064 2068 4830 4835 4000 5
      48 1
      2357 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_17ba_pPos m8a_17ba_pNeg m8a_17ba_pPosCol m8a_17ba_pNegCol
      2064 2068 4830 4835 4000 5
      48 1
      577 64 (m8a_17ba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_119 <|
  hr
private theorem m8a_17ba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_17ba_pPos m8a_17ba_pNeg m8a_17ba_pPosCol m8a_17ba_pNegCol
      2064 2068 4830 4835 4000 5
      48 1
      2357 64 m8a_17ba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_17ba_od5_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_17ba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_17ba_pPos m8a_17ba_pNeg m8a_17ba_pPosCol m8a_17ba_pNegCol
      2064 2068 4830 4835 4000 5
      48 1
      6 1 m8a_17ba_od5_boxes = true :=
  m8a_17ba_od5_ok_s0 <|
  m8a_17ba_od5_ok_s1 <|
  m8a_17ba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
