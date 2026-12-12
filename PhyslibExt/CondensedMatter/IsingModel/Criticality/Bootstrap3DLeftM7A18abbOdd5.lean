/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A18abbCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.515]x[1.20125,1.2025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7a_18abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_18abb_od5_0 :
    m7a_18abb_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_1 :
    m7a_18abb_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_2 :
    m7a_18abb_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_3 :
    m7a_18abb_odBoxOk 5
      ⟨100, 101, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_4 :
    m7a_18abb_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_5 :
    m7a_18abb_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_6 :
    m7a_18abb_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_7 :
    m7a_18abb_odBoxOk 5
      ⟨410, 411, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_8 :
    m7a_18abb_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_9 :
    m7a_18abb_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_10 :
    m7a_18abb_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_11 :
    m7a_18abb_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_12 :
    m7a_18abb_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_13 :
    m7a_18abb_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_14 :
    m7a_18abb_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_15 :
    m7a_18abb_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_16 :
    m7a_18abb_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_17 :
    m7a_18abb_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_18 :
    m7a_18abb_odBoxOk 5
      ⟨421, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_19 :
    m7a_18abb_odBoxOk 5
      ⟨423, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_20 :
    m7a_18abb_odBoxOk 5
      ⟨425, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_21 :
    m7a_18abb_odBoxOk 5
      ⟨427, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_22 :
    m7a_18abb_odBoxOk 5
      ⟨429, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_23 :
    m7a_18abb_odBoxOk 5
      ⟨431, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_24 :
    m7a_18abb_odBoxOk 5
      ⟨433, 435, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_25 :
    m7a_18abb_odBoxOk 5
      ⟨435, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_26 :
    m7a_18abb_odBoxOk 5
      ⟨437, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_27 :
    m7a_18abb_odBoxOk 5
      ⟨441, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_28 :
    m7a_18abb_odBoxOk 5
      ⟨445, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_29 :
    m7a_18abb_odBoxOk 5
      ⟨449, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_30 :
    m7a_18abb_odBoxOk 5
      ⟨453, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_31 :
    m7a_18abb_odBoxOk 5
      ⟨457, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_32 :
    m7a_18abb_odBoxOk 5
      ⟨461, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_33 :
    m7a_18abb_odBoxOk 5
      ⟨465, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_34 :
    m7a_18abb_odBoxOk 5
      ⟨469, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_35 :
    m7a_18abb_odBoxOk 5
      ⟨473, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_36 :
    m7a_18abb_odBoxOk 5
      ⟨477, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_37 :
    m7a_18abb_odBoxOk 5
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_38 :
    m7a_18abb_odBoxOk 5
      ⟨485, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_39 :
    m7a_18abb_odBoxOk 5
      ⟨489, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_40 :
    m7a_18abb_odBoxOk 5
      ⟨493, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_41 :
    m7a_18abb_odBoxOk 5
      ⟨497, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_42 :
    m7a_18abb_odBoxOk 5
      ⟨501, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_43 :
    m7a_18abb_odBoxOk 5
      ⟨505, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_44 :
    m7a_18abb_odBoxOk 5
      ⟨509, 513, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_45 :
    m7a_18abb_odBoxOk 5
      ⟨513, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_46 :
    m7a_18abb_odBoxOk 5
      ⟨517, 521, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_47 :
    m7a_18abb_odBoxOk 5
      ⟨521, 525, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_48 :
    m7a_18abb_odBoxOk 5
      ⟨525, 529, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_49 :
    m7a_18abb_odBoxOk 5
      ⟨529, 533, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_50 :
    m7a_18abb_odBoxOk 5
      ⟨533, 537, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_51 :
    m7a_18abb_odBoxOk 5
      ⟨537, 541, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_52 :
    m7a_18abb_odBoxOk 5
      ⟨541, 545, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_53 :
    m7a_18abb_odBoxOk 5
      ⟨545, 549, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_54 :
    m7a_18abb_odBoxOk 5
      ⟨549, 553, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_55 :
    m7a_18abb_odBoxOk 5
      ⟨553, 557, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_56 :
    m7a_18abb_odBoxOk 5
      ⟨557, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_57 :
    m7a_18abb_odBoxOk 5
      ⟨561, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_58 :
    m7a_18abb_odBoxOk 5
      ⟨565, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_59 :
    m7a_18abb_odBoxOk 5
      ⟨569, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_60 :
    m7a_18abb_odBoxOk 5
      ⟨573, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_61 :
    m7a_18abb_odBoxOk 5
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_62 :
    m7a_18abb_odBoxOk 5
      ⟨581, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_63 :
    m7a_18abb_odBoxOk 5
      ⟨585, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_64 :
    m7a_18abb_odBoxOk 5
      ⟨589, 597, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_65 :
    m7a_18abb_odBoxOk 5
      ⟨597, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_66 :
    m7a_18abb_odBoxOk 5
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_67 :
    m7a_18abb_odBoxOk 5
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_68 :
    m7a_18abb_odBoxOk 5
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_69 :
    m7a_18abb_odBoxOk 5
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_70 :
    m7a_18abb_odBoxOk 5
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_71 :
    m7a_18abb_odBoxOk 5
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_72 :
    m7a_18abb_odBoxOk 5
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_73 :
    m7a_18abb_odBoxOk 5
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_74 :
    m7a_18abb_odBoxOk 5
      ⟨669, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_75 :
    m7a_18abb_odBoxOk 5
      ⟨677, 685, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_76 :
    m7a_18abb_odBoxOk 5
      ⟨685, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_77 :
    m7a_18abb_odBoxOk 5
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_78 :
    m7a_18abb_odBoxOk 5
      ⟨717, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_79 :
    m7a_18abb_odBoxOk 5
      ⟨733, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_80 :
    m7a_18abb_odBoxOk 5
      ⟨749, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_81 :
    m7a_18abb_odBoxOk 5
      ⟨765, 781, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_82 :
    m7a_18abb_odBoxOk 5
      ⟨781, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_83 :
    m7a_18abb_odBoxOk 5
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_84 :
    m7a_18abb_odBoxOk 5
      ⟨813, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_85 :
    m7a_18abb_odBoxOk 5
      ⟨829, 845, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_86 :
    m7a_18abb_odBoxOk 5
      ⟨845, 861, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_87 :
    m7a_18abb_odBoxOk 5
      ⟨861, 877, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_88 :
    m7a_18abb_odBoxOk 5
      ⟨877, 909, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_89 :
    m7a_18abb_odBoxOk 5
      ⟨909, 941, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_90 :
    m7a_18abb_odBoxOk 5
      ⟨941, 973, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_91 :
    m7a_18abb_odBoxOk 5
      ⟨973, 1005, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_92 :
    m7a_18abb_odBoxOk 5
      ⟨1005, 1037, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_93 :
    m7a_18abb_odBoxOk 5
      ⟨1037, 1069, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_94 :
    m7a_18abb_odBoxOk 5
      ⟨1069, 1101, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_95 :
    m7a_18abb_odBoxOk 5
      ⟨1101, 1133, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_96 :
    m7a_18abb_odBoxOk 5
      ⟨1133, 1165, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_97 :
    m7a_18abb_odBoxOk 5
      ⟨1165, 1197, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_98 :
    m7a_18abb_odBoxOk 5
      ⟨1197, 1229, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_99 :
    m7a_18abb_odBoxOk 5
      ⟨1229, 1261, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_100 :
    m7a_18abb_odBoxOk 5
      ⟨1261, 1325, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_101 :
    m7a_18abb_odBoxOk 5
      ⟨1325, 1389, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_102 :
    m7a_18abb_odBoxOk 5
      ⟨1389, 1453, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_103 :
    m7a_18abb_odBoxOk 5
      ⟨1453, 1517, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_104 :
    m7a_18abb_odBoxOk 5
      ⟨1517, 1581, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_105 :
    m7a_18abb_odBoxOk 5
      ⟨1581, 1645, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_106 :
    m7a_18abb_odBoxOk 5
      ⟨1645, 1709, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_107 :
    m7a_18abb_odBoxOk 5
      ⟨1709, 1773, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_108 :
    m7a_18abb_odBoxOk 5
      ⟨1773, 1837, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_109 :
    m7a_18abb_odBoxOk 5
      ⟨1837, 1901, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_110 :
    m7a_18abb_odBoxOk 5
      ⟨1901, 1965, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_111 :
    m7a_18abb_odBoxOk 5
      ⟨1965, 2029, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_112 :
    m7a_18abb_odBoxOk 5
      ⟨2029, 2157, 64, 17, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_113 :
    m7a_18abb_odBoxOk 5
      ⟨2157, 2285, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_114 :
    m7a_18abb_odBoxOk 5
      ⟨2285, 2413, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_115 :
    m7a_18abb_odBoxOk 5
      ⟨2413, 2541, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_116 :
    m7a_18abb_odBoxOk 5
      ⟨2541, 2669, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_117 :
    m7a_18abb_odBoxOk 5
      ⟨2669, 2797, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_118 :
    m7a_18abb_odBoxOk 5
      ⟨2797, 2925, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_119 :
    m7a_18abb_odBoxOk 5
      ⟨2925, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 5
      48 1
      573 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 5
      48 1
      6 1 (m7a_18abb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_59 <|
  hr
private theorem m7a_18abb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 5
      48 1
      573 64 m7a_18abb_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od5_119 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_18abb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 5
      48 1
      6 1 m7a_18abb_od5_boxes = true :=
  m7a_18abb_od5_ok_s0 <|
  m7a_18abb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
