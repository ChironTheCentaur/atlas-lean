/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A15aCore

/-!
# Mixed Odd Chunk 2 for `[0.512,0.5135]x[1.275,1.2775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_15a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_15a_od2_0 :
    m7a_15a_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_1 :
    m7a_15a_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_2 :
    m7a_15a_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_3 :
    m7a_15a_odBoxOk 2
      ⟨51, 52, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_4 :
    m7a_15a_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_5 :
    m7a_15a_odBoxOk 2
      ⟨105, 106, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_6 :
    m7a_15a_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_7 :
    m7a_15a_odBoxOk 2
      ⟨107, 108, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_8 :
    m7a_15a_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_9 :
    m7a_15a_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_10 :
    m7a_15a_odBoxOk 2
      ⟨218, 219, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_11 :
    m7a_15a_odBoxOk 2
      ⟨219, 220, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_12 :
    m7a_15a_odBoxOk 2
      ⟨220, 221, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_13 :
    m7a_15a_odBoxOk 2
      ⟨221, 222, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_14 :
    m7a_15a_odBoxOk 2
      ⟨222, 223, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_15 :
    m7a_15a_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_16 :
    m7a_15a_odBoxOk 2
      ⟨448, 449, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_17 :
    m7a_15a_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_18 :
    m7a_15a_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_19 :
    m7a_15a_odBoxOk 2
      ⟨451, 453, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_20 :
    m7a_15a_odBoxOk 2
      ⟨453, 455, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_21 :
    m7a_15a_odBoxOk 2
      ⟨455, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_22 :
    m7a_15a_odBoxOk 2
      ⟨457, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_23 :
    m7a_15a_odBoxOk 2
      ⟨459, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_24 :
    m7a_15a_odBoxOk 2
      ⟨461, 463, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_25 :
    m7a_15a_odBoxOk 2
      ⟨463, 465, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_26 :
    m7a_15a_odBoxOk 2
      ⟨465, 467, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_27 :
    m7a_15a_odBoxOk 2
      ⟨467, 469, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_28 :
    m7a_15a_odBoxOk 2
      ⟨469, 473, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_29 :
    m7a_15a_odBoxOk 2
      ⟨473, 477, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_30 :
    m7a_15a_odBoxOk 2
      ⟨477, 481, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_31 :
    m7a_15a_odBoxOk 2
      ⟨481, 485, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_32 :
    m7a_15a_odBoxOk 2
      ⟨485, 489, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_33 :
    m7a_15a_odBoxOk 2
      ⟨489, 493, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_34 :
    m7a_15a_odBoxOk 2
      ⟨493, 497, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_35 :
    m7a_15a_odBoxOk 2
      ⟨497, 501, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_36 :
    m7a_15a_odBoxOk 2
      ⟨501, 505, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_37 :
    m7a_15a_odBoxOk 2
      ⟨505, 509, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_38 :
    m7a_15a_odBoxOk 2
      ⟨509, 513, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_39 :
    m7a_15a_odBoxOk 2
      ⟨513, 517, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_40 :
    m7a_15a_odBoxOk 2
      ⟨517, 521, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_41 :
    m7a_15a_odBoxOk 2
      ⟨521, 525, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_42 :
    m7a_15a_odBoxOk 2
      ⟨525, 529, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_43 :
    m7a_15a_odBoxOk 2
      ⟨529, 533, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_44 :
    m7a_15a_odBoxOk 2
      ⟨533, 537, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_45 :
    m7a_15a_odBoxOk 2
      ⟨537, 541, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_46 :
    m7a_15a_odBoxOk 2
      ⟨541, 545, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_47 :
    m7a_15a_odBoxOk 2
      ⟨545, 549, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_48 :
    m7a_15a_odBoxOk 2
      ⟨549, 553, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_49 :
    m7a_15a_odBoxOk 2
      ⟨553, 557, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_50 :
    m7a_15a_odBoxOk 2
      ⟨557, 561, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_51 :
    m7a_15a_odBoxOk 2
      ⟨561, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_52 :
    m7a_15a_odBoxOk 2
      ⟨565, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_53 :
    m7a_15a_odBoxOk 2
      ⟨569, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_54 :
    m7a_15a_odBoxOk 2
      ⟨573, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_55 :
    m7a_15a_odBoxOk 2
      ⟨577, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_56 :
    m7a_15a_odBoxOk 2
      ⟨581, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_57 :
    m7a_15a_odBoxOk 2
      ⟨585, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_58 :
    m7a_15a_odBoxOk 2
      ⟨589, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_59 :
    m7a_15a_odBoxOk 2
      ⟨593, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_60 :
    m7a_15a_odBoxOk 2
      ⟨597, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_61 :
    m7a_15a_odBoxOk 2
      ⟨601, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_62 :
    m7a_15a_odBoxOk 2
      ⟨605, 609, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_63 :
    m7a_15a_odBoxOk 2
      ⟨609, 613, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_64 :
    m7a_15a_odBoxOk 2
      ⟨613, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_65 :
    m7a_15a_odBoxOk 2
      ⟨617, 621, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_66 :
    m7a_15a_odBoxOk 2
      ⟨621, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_67 :
    m7a_15a_odBoxOk 2
      ⟨629, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_68 :
    m7a_15a_odBoxOk 2
      ⟨637, 645, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_69 :
    m7a_15a_odBoxOk 2
      ⟨645, 653, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_70 :
    m7a_15a_odBoxOk 2
      ⟨653, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_71 :
    m7a_15a_odBoxOk 2
      ⟨661, 669, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_72 :
    m7a_15a_odBoxOk 2
      ⟨669, 677, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_73 :
    m7a_15a_odBoxOk 2
      ⟨677, 685, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_74 :
    m7a_15a_odBoxOk 2
      ⟨685, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_75 :
    m7a_15a_odBoxOk 2
      ⟨701, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_76 :
    m7a_15a_odBoxOk 2
      ⟨717, 733, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_77 :
    m7a_15a_odBoxOk 2
      ⟨733, 749, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_78 :
    m7a_15a_odBoxOk 2
      ⟨749, 765, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_79 :
    m7a_15a_odBoxOk 2
      ⟨765, 781, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_80 :
    m7a_15a_odBoxOk 2
      ⟨781, 797, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_81 :
    m7a_15a_odBoxOk 2
      ⟨797, 813, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_82 :
    m7a_15a_odBoxOk 2
      ⟨813, 829, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_83 :
    m7a_15a_odBoxOk 2
      ⟨829, 845, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_84 :
    m7a_15a_odBoxOk 2
      ⟨845, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_85 :
    m7a_15a_odBoxOk 2
      ⟨877, 909, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_86 :
    m7a_15a_odBoxOk 2
      ⟨909, 941, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_87 :
    m7a_15a_odBoxOk 2
      ⟨941, 973, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_88 :
    m7a_15a_odBoxOk 2
      ⟨973, 1005, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_89 :
    m7a_15a_odBoxOk 2
      ⟨1005, 1037, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_90 :
    m7a_15a_odBoxOk 2
      ⟨1037, 1069, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_91 :
    m7a_15a_odBoxOk 2
      ⟨1069, 1101, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_92 :
    m7a_15a_odBoxOk 2
      ⟨1101, 1133, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_93 :
    m7a_15a_odBoxOk 2
      ⟨1133, 1165, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_94 :
    m7a_15a_odBoxOk 2
      ⟨1165, 1197, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_95 :
    m7a_15a_odBoxOk 2
      ⟨1197, 1229, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_96 :
    m7a_15a_odBoxOk 2
      ⟨1229, 1261, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_97 :
    m7a_15a_odBoxOk 2
      ⟨1261, 1325, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_98 :
    m7a_15a_odBoxOk 2
      ⟨1325, 1389, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_99 :
    m7a_15a_odBoxOk 2
      ⟨1389, 1453, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_100 :
    m7a_15a_odBoxOk 2
      ⟨1453, 1517, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_101 :
    m7a_15a_odBoxOk 2
      ⟨1517, 1581, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_102 :
    m7a_15a_odBoxOk 2
      ⟨1581, 1645, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_103 :
    m7a_15a_odBoxOk 2
      ⟨1645, 1709, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_104 :
    m7a_15a_odBoxOk 2
      ⟨1709, 1773, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_105 :
    m7a_15a_odBoxOk 2
      ⟨1773, 1837, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_106 :
    m7a_15a_odBoxOk 2
      ⟨1837, 1901, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_107 :
    m7a_15a_odBoxOk 2
      ⟨1901, 1965, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_108 :
    m7a_15a_odBoxOk 2
      ⟨1965, 2029, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_109 :
    m7a_15a_odBoxOk 2
      ⟨2029, 2093, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_110 :
    m7a_15a_odBoxOk 2
      ⟨2093, 2221, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_111 :
    m7a_15a_odBoxOk 2
      ⟨2221, 2349, 128, 31, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_112 :
    m7a_15a_odBoxOk 2
      ⟨2349, 2477, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_113 :
    m7a_15a_odBoxOk 2
      ⟨2477, 2605, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_114 :
    m7a_15a_odBoxOk 2
      ⟨2605, 2733, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_115 :
    m7a_15a_odBoxOk 2
      ⟨2733, 2861, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_116 :
    m7a_15a_odBoxOk 2
      ⟨2861, 2989, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_117 :
    m7a_15a_odBoxOk 2
      ⟨2989, 3117, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_118 :
    m7a_15a_odBoxOk 2
      ⟨3117, 3245, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_119 :
    m7a_15a_odBoxOk 2
      ⟨3245, 3373, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_120 :
    m7a_15a_odBoxOk 2
      ⟨3373, 3501, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_121 :
    m7a_15a_odBoxOk 2
      ⟨3501, 3757, 128, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_122 :
    m7a_15a_odBoxOk 2
      ⟨3757, 4013, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_123 :
    m7a_15a_odBoxOk 2
      ⟨4013, 4269, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_124 :
    m7a_15a_odBoxOk 2
      ⟨4269, 4525, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_125 :
    m7a_15a_odBoxOk 2
      ⟨4525, 4781, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_126 :
    m7a_15a_odBoxOk 2
      ⟨4781, 5037, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_127 :
    m7a_15a_odBoxOk 2
      ⟨5037, 5293, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_128 :
    m7a_15a_odBoxOk 2
      ⟨5293, 5549, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_129 :
    m7a_15a_odBoxOk 2
      ⟨5549, 5805, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_130 :
    m7a_15a_odBoxOk 2
      ⟨5805, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_15a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_15a_pPos m7a_15a_pNeg m7a_15a_pPosCol m7a_15a_pNegCol
      1024 1027 2550 2555 2000 2
      48 1
      597 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_15a_pPos m7a_15a_pNeg m7a_15a_pPosCol m7a_15a_pNegCol
      1024 1027 2550 2555 2000 2
      48 1
      3 1 (m7a_15a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_59 <|
  hr
private theorem m7a_15a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_15a_pPos m7a_15a_pNeg m7a_15a_pPosCol m7a_15a_pNegCol
      1024 1027 2550 2555 2000 2
      48 1
      3373 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_15a_pPos m7a_15a_pNeg m7a_15a_pPosCol m7a_15a_pNegCol
      1024 1027 2550 2555 2000 2
      48 1
      597 128 (m7a_15a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_119 <|
  hr
private theorem m7a_15a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_15a_pPos m7a_15a_pNeg m7a_15a_pPosCol m7a_15a_pNegCol
      1024 1027 2550 2555 2000 2
      48 1
      3373 128 m7a_15a_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_15a_od2_130 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_15a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_15a_pPos m7a_15a_pNeg m7a_15a_pPosCol m7a_15a_pNegCol
      1024 1027 2550 2555 2000 2
      48 1
      3 1 m7a_15a_od2_boxes = true :=
  m7a_15a_od2_ok_s0 <|
  m7a_15a_od2_ok_s1 <|
  m7a_15a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
