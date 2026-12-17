/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaCore

/-!
# Mixed Odd Chunk 2 for `[0.5177,0.5184]x[1.3185,1.31925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3b_09bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbba_od2_0 :
    b3b_09bbba_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_1 :
    b3b_09bbba_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_2 :
    b3b_09bbba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_3 :
    b3b_09bbba_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_4 :
    b3b_09bbba_odBoxOk 2
      ⟨104, 105, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_5 :
    b3b_09bbba_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_6 :
    b3b_09bbba_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_7 :
    b3b_09bbba_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_8 :
    b3b_09bbba_odBoxOk 2
      ⟨108, 109, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_9 :
    b3b_09bbba_odBoxOk 2
      ⟨218, 219, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_10 :
    b3b_09bbba_odBoxOk 2
      ⟨219, 220, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_11 :
    b3b_09bbba_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_12 :
    b3b_09bbba_odBoxOk 2
      ⟨221, 222, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_13 :
    b3b_09bbba_odBoxOk 2
      ⟨222, 223, 64, 45, 18, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_14 :
    b3b_09bbba_odBoxOk 2
      ⟨223, 224, 64, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_15 :
    b3b_09bbba_odBoxOk 2
      ⟨448, 449, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_16 :
    b3b_09bbba_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_17 :
    b3b_09bbba_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_18 :
    b3b_09bbba_odBoxOk 2
      ⟨451, 452, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_19 :
    b3b_09bbba_odBoxOk 2
      ⟨452, 453, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_20 :
    b3b_09bbba_odBoxOk 2
      ⟨453, 455, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_21 :
    b3b_09bbba_odBoxOk 2
      ⟨455, 457, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_22 :
    b3b_09bbba_odBoxOk 2
      ⟨457, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_23 :
    b3b_09bbba_odBoxOk 2
      ⟨459, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_24 :
    b3b_09bbba_odBoxOk 2
      ⟨461, 463, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_25 :
    b3b_09bbba_odBoxOk 2
      ⟨463, 465, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_26 :
    b3b_09bbba_odBoxOk 2
      ⟨465, 467, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_27 :
    b3b_09bbba_odBoxOk 2
      ⟨467, 469, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_28 :
    b3b_09bbba_odBoxOk 2
      ⟨469, 473, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_29 :
    b3b_09bbba_odBoxOk 2
      ⟨473, 477, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_30 :
    b3b_09bbba_odBoxOk 2
      ⟨477, 481, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_31 :
    b3b_09bbba_odBoxOk 2
      ⟨481, 485, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_32 :
    b3b_09bbba_odBoxOk 2
      ⟨485, 489, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_33 :
    b3b_09bbba_odBoxOk 2
      ⟨489, 493, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_34 :
    b3b_09bbba_odBoxOk 2
      ⟨493, 497, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_35 :
    b3b_09bbba_odBoxOk 2
      ⟨497, 501, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_36 :
    b3b_09bbba_odBoxOk 2
      ⟨501, 505, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_37 :
    b3b_09bbba_odBoxOk 2
      ⟨505, 509, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_38 :
    b3b_09bbba_odBoxOk 2
      ⟨509, 513, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_39 :
    b3b_09bbba_odBoxOk 2
      ⟨513, 517, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_40 :
    b3b_09bbba_odBoxOk 2
      ⟨517, 521, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_41 :
    b3b_09bbba_odBoxOk 2
      ⟨521, 525, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_42 :
    b3b_09bbba_odBoxOk 2
      ⟨525, 529, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_43 :
    b3b_09bbba_odBoxOk 2
      ⟨529, 533, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_44 :
    b3b_09bbba_odBoxOk 2
      ⟨533, 537, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_45 :
    b3b_09bbba_odBoxOk 2
      ⟨537, 541, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_46 :
    b3b_09bbba_odBoxOk 2
      ⟨541, 545, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_47 :
    b3b_09bbba_odBoxOk 2
      ⟨545, 549, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_48 :
    b3b_09bbba_odBoxOk 2
      ⟨549, 553, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_49 :
    b3b_09bbba_odBoxOk 2
      ⟨553, 557, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_50 :
    b3b_09bbba_odBoxOk 2
      ⟨557, 561, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_51 :
    b3b_09bbba_odBoxOk 2
      ⟨561, 565, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_52 :
    b3b_09bbba_odBoxOk 2
      ⟨565, 569, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_53 :
    b3b_09bbba_odBoxOk 2
      ⟨569, 573, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_54 :
    b3b_09bbba_odBoxOk 2
      ⟨573, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_55 :
    b3b_09bbba_odBoxOk 2
      ⟨577, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_56 :
    b3b_09bbba_odBoxOk 2
      ⟨581, 583, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_57 :
    b3b_09bbba_odBoxOk 2
      ⟨583, 585, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_58 :
    b3b_09bbba_odBoxOk 2
      ⟨585, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_59 :
    b3b_09bbba_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_60 :
    b3b_09bbba_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_61 :
    b3b_09bbba_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_62 :
    b3b_09bbba_odBoxOk 2
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_63 :
    b3b_09bbba_odBoxOk 2
      ⟨595, 597, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_64 :
    b3b_09bbba_odBoxOk 2
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_65 :
    b3b_09bbba_odBoxOk 2
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_66 :
    b3b_09bbba_odBoxOk 2
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_67 :
    b3b_09bbba_odBoxOk 2
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_68 :
    b3b_09bbba_odBoxOk 2
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_69 :
    b3b_09bbba_odBoxOk 2
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_70 :
    b3b_09bbba_odBoxOk 2
      ⟨603, 605, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_71 :
    b3b_09bbba_odBoxOk 2
      ⟨605, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_72 :
    b3b_09bbba_odBoxOk 2
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_73 :
    b3b_09bbba_odBoxOk 2
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_74 :
    b3b_09bbba_odBoxOk 2
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_75 :
    b3b_09bbba_odBoxOk 2
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_76 :
    b3b_09bbba_odBoxOk 2
      ⟨615, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_77 :
    b3b_09bbba_odBoxOk 2
      ⟨617, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_78 :
    b3b_09bbba_odBoxOk 2
      ⟨621, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_79 :
    b3b_09bbba_odBoxOk 2
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_80 :
    b3b_09bbba_odBoxOk 2
      ⟨629, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_81 :
    b3b_09bbba_odBoxOk 2
      ⟨633, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_82 :
    b3b_09bbba_odBoxOk 2
      ⟨637, 641, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_83 :
    b3b_09bbba_odBoxOk 2
      ⟨641, 645, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_84 :
    b3b_09bbba_odBoxOk 2
      ⟨645, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_85 :
    b3b_09bbba_odBoxOk 2
      ⟨653, 661, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_86 :
    b3b_09bbba_odBoxOk 2
      ⟨661, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_87 :
    b3b_09bbba_odBoxOk 2
      ⟨669, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_88 :
    b3b_09bbba_odBoxOk 2
      ⟨677, 685, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_89 :
    b3b_09bbba_odBoxOk 2
      ⟨685, 693, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_90 :
    b3b_09bbba_odBoxOk 2
      ⟨693, 701, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_91 :
    b3b_09bbba_odBoxOk 2
      ⟨701, 709, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_92 :
    b3b_09bbba_odBoxOk 2
      ⟨709, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_93 :
    b3b_09bbba_odBoxOk 2
      ⟨725, 741, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_94 :
    b3b_09bbba_odBoxOk 2
      ⟨741, 757, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_95 :
    b3b_09bbba_odBoxOk 2
      ⟨757, 773, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_96 :
    b3b_09bbba_odBoxOk 2
      ⟨773, 789, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_97 :
    b3b_09bbba_odBoxOk 2
      ⟨789, 805, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_98 :
    b3b_09bbba_odBoxOk 2
      ⟨805, 821, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_99 :
    b3b_09bbba_odBoxOk 2
      ⟨821, 837, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_100 :
    b3b_09bbba_odBoxOk 2
      ⟨837, 853, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_101 :
    b3b_09bbba_odBoxOk 2
      ⟨853, 869, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_102 :
    b3b_09bbba_odBoxOk 2
      ⟨869, 901, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_103 :
    b3b_09bbba_odBoxOk 2
      ⟨901, 933, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_104 :
    b3b_09bbba_odBoxOk 2
      ⟨933, 965, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_105 :
    b3b_09bbba_odBoxOk 2
      ⟨965, 997, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_106 :
    b3b_09bbba_odBoxOk 2
      ⟨997, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_107 :
    b3b_09bbba_odBoxOk 2
      ⟨1029, 1061, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_108 :
    b3b_09bbba_odBoxOk 2
      ⟨1061, 1093, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_109 :
    b3b_09bbba_odBoxOk 2
      ⟨1093, 1125, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_110 :
    b3b_09bbba_odBoxOk 2
      ⟨1125, 1157, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_111 :
    b3b_09bbba_odBoxOk 2
      ⟨1157, 1189, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_112 :
    b3b_09bbba_odBoxOk 2
      ⟨1189, 1221, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_113 :
    b3b_09bbba_odBoxOk 2
      ⟨1221, 1253, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_114 :
    b3b_09bbba_odBoxOk 2
      ⟨1253, 1317, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_115 :
    b3b_09bbba_odBoxOk 2
      ⟨1317, 1381, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_116 :
    b3b_09bbba_odBoxOk 2
      ⟨1381, 1445, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_117 :
    b3b_09bbba_odBoxOk 2
      ⟨1445, 1509, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_118 :
    b3b_09bbba_odBoxOk 2
      ⟨1509, 1573, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_119 :
    b3b_09bbba_odBoxOk 2
      ⟨1573, 1637, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_120 :
    b3b_09bbba_odBoxOk 2
      ⟨1637, 1701, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_121 :
    b3b_09bbba_odBoxOk 2
      ⟨1701, 1765, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_122 :
    b3b_09bbba_odBoxOk 2
      ⟨1765, 1829, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_123 :
    b3b_09bbba_odBoxOk 2
      ⟨1829, 1893, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_124 :
    b3b_09bbba_odBoxOk 2
      ⟨1893, 1957, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_125 :
    b3b_09bbba_odBoxOk 2
      ⟨1957, 2085, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_126 :
    b3b_09bbba_odBoxOk 2
      ⟨2085, 2213, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_127 :
    b3b_09bbba_odBoxOk 2
      ⟨2213, 2341, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_128 :
    b3b_09bbba_odBoxOk 2
      ⟨2341, 2469, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_129 :
    b3b_09bbba_odBoxOk 2
      ⟨2469, 2597, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_130 :
    b3b_09bbba_odBoxOk 2
      ⟨2597, 2725, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_131 :
    b3b_09bbba_odBoxOk 2
      ⟨2725, 2853, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_132 :
    b3b_09bbba_odBoxOk 2
      ⟨2853, 2981, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_133 :
    b3b_09bbba_odBoxOk 2
      ⟨2981, 3237, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_134 :
    b3b_09bbba_odBoxOk 2
      ⟨3237, 3493, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_135 :
    b3b_09bbba_odBoxOk 2
      ⟨3493, 3749, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_136 :
    b3b_09bbba_odBoxOk 2
      ⟨3749, 4005, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_137 :
    b3b_09bbba_odBoxOk 2
      ⟨4005, 4261, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_138 :
    b3b_09bbba_odBoxOk 2
      ⟨4261, 4517, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_139 :
    b3b_09bbba_odBoxOk 2
      ⟨4517, 4773, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_140 :
    b3b_09bbba_odBoxOk 2
      ⟨4773, 5029, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_141 :
    b3b_09bbba_odBoxOk 2
      ⟨5029, 5541, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_142 :
    b3b_09bbba_odBoxOk 2
      ⟨5541, 6053, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_143 :
    b3b_09bbba_odBoxOk 2
      ⟨6053, 6144, 128, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_pPos b3b_09bbba_pNeg b3b_09bbba_pPosCol b3b_09bbba_pNegCol
      10354 10368 26370 26385 20000 2
      48 1
      589 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_pPos b3b_09bbba_pNeg b3b_09bbba_pPosCol b3b_09bbba_pNegCol
      10354 10368 26370 26385 20000 2
      48 1
      3 1 (b3b_09bbba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_59 <|
  hr
private theorem b3b_09bbba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_pPos b3b_09bbba_pNeg b3b_09bbba_pPosCol b3b_09bbba_pNegCol
      10354 10368 26370 26385 20000 2
      48 1
      1637 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_pPos b3b_09bbba_pNeg b3b_09bbba_pPosCol b3b_09bbba_pNegCol
      10354 10368 26370 26385 20000 2
      48 1
      589 128 (b3b_09bbba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_119 <|
  hr
private theorem b3b_09bbba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_pPos b3b_09bbba_pNeg b3b_09bbba_pPosCol b3b_09bbba_pNegCol
      10354 10368 26370 26385 20000 2
      48 1
      1637 128 b3b_09bbba_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_od2_143 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_pPos b3b_09bbba_pNeg b3b_09bbba_pPosCol b3b_09bbba_pNegCol
      10354 10368 26370 26385 20000 2
      48 1
      3 1 b3b_09bbba_od2_boxes = true :=
  b3b_09bbba_od2_ok_s0 <|
  b3b_09bbba_od2_ok_s1 <|
  b3b_09bbba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
