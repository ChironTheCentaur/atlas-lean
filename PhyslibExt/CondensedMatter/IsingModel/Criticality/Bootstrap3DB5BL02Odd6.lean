/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL02Core

/-!
# Mixed Odd Chunk 6 for `[0.517,0.5177]x[1.385375,1.386313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5bl_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_02_od6_0 :
    b5bl_02_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_1 :
    b5bl_02_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_2 :
    b5bl_02_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_3 :
    b5bl_02_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_4 :
    b5bl_02_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_5 :
    b5bl_02_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_6 :
    b5bl_02_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_7 :
    b5bl_02_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_8 :
    b5bl_02_odBoxOk 6
      ⟨238, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_9 :
    b5bl_02_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_10 :
    b5bl_02_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_11 :
    b5bl_02_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_12 :
    b5bl_02_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_13 :
    b5bl_02_odBoxOk 6
      ⟨485, 486, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_14 :
    b5bl_02_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_15 :
    b5bl_02_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_16 :
    b5bl_02_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_17 :
    b5bl_02_odBoxOk 6
      ⟨489, 490, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_18 :
    b5bl_02_odBoxOk 6
      ⟨490, 491, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_19 :
    b5bl_02_odBoxOk 6
      ⟨491, 492, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_20 :
    b5bl_02_odBoxOk 6
      ⟨492, 493, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_21 :
    b5bl_02_odBoxOk 6
      ⟨493, 494, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_22 :
    b5bl_02_odBoxOk 6
      ⟨494, 495, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_23 :
    b5bl_02_odBoxOk 6
      ⟨495, 496, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_24 :
    b5bl_02_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_25 :
    b5bl_02_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_26 :
    b5bl_02_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_27 :
    b5bl_02_odBoxOk 6
      ⟨499, 500, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_28 :
    b5bl_02_odBoxOk 6
      ⟨500, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_29 :
    b5bl_02_odBoxOk 6
      ⟨501, 503, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_30 :
    b5bl_02_odBoxOk 6
      ⟨503, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_31 :
    b5bl_02_odBoxOk 6
      ⟨505, 507, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_32 :
    b5bl_02_odBoxOk 6
      ⟨507, 509, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_33 :
    b5bl_02_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_34 :
    b5bl_02_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_35 :
    b5bl_02_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_36 :
    b5bl_02_odBoxOk 6
      ⟨515, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_37 :
    b5bl_02_odBoxOk 6
      ⟨517, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_38 :
    b5bl_02_odBoxOk 6
      ⟨519, 521, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_39 :
    b5bl_02_odBoxOk 6
      ⟨521, 525, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_40 :
    b5bl_02_odBoxOk 6
      ⟨525, 529, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_41 :
    b5bl_02_odBoxOk 6
      ⟨529, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_42 :
    b5bl_02_odBoxOk 6
      ⟨533, 537, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_43 :
    b5bl_02_odBoxOk 6
      ⟨537, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_44 :
    b5bl_02_odBoxOk 6
      ⟨541, 545, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_45 :
    b5bl_02_odBoxOk 6
      ⟨545, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_46 :
    b5bl_02_odBoxOk 6
      ⟨549, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_47 :
    b5bl_02_odBoxOk 6
      ⟨553, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_48 :
    b5bl_02_odBoxOk 6
      ⟨557, 561, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_49 :
    b5bl_02_odBoxOk 6
      ⟨561, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_50 :
    b5bl_02_odBoxOk 6
      ⟨565, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_51 :
    b5bl_02_odBoxOk 6
      ⟨569, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_52 :
    b5bl_02_odBoxOk 6
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_53 :
    b5bl_02_odBoxOk 6
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_54 :
    b5bl_02_odBoxOk 6
      ⟨581, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_55 :
    b5bl_02_odBoxOk 6
      ⟨585, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_56 :
    b5bl_02_odBoxOk 6
      ⟨589, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_57 :
    b5bl_02_odBoxOk 6
      ⟨593, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_58 :
    b5bl_02_odBoxOk 6
      ⟨597, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_59 :
    b5bl_02_odBoxOk 6
      ⟨601, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_60 :
    b5bl_02_odBoxOk 6
      ⟨605, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_61 :
    b5bl_02_odBoxOk 6
      ⟨609, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_62 :
    b5bl_02_odBoxOk 6
      ⟨613, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_63 :
    b5bl_02_odBoxOk 6
      ⟨617, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_64 :
    b5bl_02_odBoxOk 6
      ⟨621, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_65 :
    b5bl_02_odBoxOk 6
      ⟨625, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_66 :
    b5bl_02_odBoxOk 6
      ⟨629, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_67 :
    b5bl_02_odBoxOk 6
      ⟨633, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_68 :
    b5bl_02_odBoxOk 6
      ⟨637, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_69 :
    b5bl_02_odBoxOk 6
      ⟨641, 645, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_70 :
    b5bl_02_odBoxOk 6
      ⟨645, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_71 :
    b5bl_02_odBoxOk 6
      ⟨649, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_72 :
    b5bl_02_odBoxOk 6
      ⟨653, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_73 :
    b5bl_02_odBoxOk 6
      ⟨657, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_74 :
    b5bl_02_odBoxOk 6
      ⟨661, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_75 :
    b5bl_02_odBoxOk 6
      ⟨665, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_76 :
    b5bl_02_odBoxOk 6
      ⟨669, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_77 :
    b5bl_02_odBoxOk 6
      ⟨673, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_78 :
    b5bl_02_odBoxOk 6
      ⟨677, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_79 :
    b5bl_02_odBoxOk 6
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_80 :
    b5bl_02_odBoxOk 6
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_81 :
    b5bl_02_odBoxOk 6
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_82 :
    b5bl_02_odBoxOk 6
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_83 :
    b5bl_02_odBoxOk 6
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_84 :
    b5bl_02_odBoxOk 6
      ⟨701, 705, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_85 :
    b5bl_02_odBoxOk 6
      ⟨705, 709, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_86 :
    b5bl_02_odBoxOk 6
      ⟨709, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_87 :
    b5bl_02_odBoxOk 6
      ⟨713, 717, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_88 :
    b5bl_02_odBoxOk 6
      ⟨717, 721, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_89 :
    b5bl_02_odBoxOk 6
      ⟨721, 725, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_90 :
    b5bl_02_odBoxOk 6
      ⟨725, 729, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_91 :
    b5bl_02_odBoxOk 6
      ⟨729, 733, 64, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_92 :
    b5bl_02_odBoxOk 6
      ⟨733, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_93 :
    b5bl_02_odBoxOk 6
      ⟨735, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_94 :
    b5bl_02_odBoxOk 6
      ⟨737, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_95 :
    b5bl_02_odBoxOk 6
      ⟨739, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_96 :
    b5bl_02_odBoxOk 6
      ⟨741, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_97 :
    b5bl_02_odBoxOk 6
      ⟨743, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_98 :
    b5bl_02_odBoxOk 6
      ⟨745, 749, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_99 :
    b5bl_02_odBoxOk 6
      ⟨749, 753, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_100 :
    b5bl_02_odBoxOk 6
      ⟨753, 757, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_101 :
    b5bl_02_odBoxOk 6
      ⟨757, 761, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_102 :
    b5bl_02_odBoxOk 6
      ⟨761, 765, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_103 :
    b5bl_02_odBoxOk 6
      ⟨765, 769, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_104 :
    b5bl_02_odBoxOk 6
      ⟨769, 773, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_105 :
    b5bl_02_odBoxOk 6
      ⟨773, 777, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_106 :
    b5bl_02_odBoxOk 6
      ⟨777, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_107 :
    b5bl_02_odBoxOk 6
      ⟨781, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_108 :
    b5bl_02_odBoxOk 6
      ⟨785, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_109 :
    b5bl_02_odBoxOk 6
      ⟨789, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_110 :
    b5bl_02_odBoxOk 6
      ⟨793, 797, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_111 :
    b5bl_02_odBoxOk 6
      ⟨797, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_112 :
    b5bl_02_odBoxOk 6
      ⟨801, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_113 :
    b5bl_02_odBoxOk 6
      ⟨805, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_114 :
    b5bl_02_odBoxOk 6
      ⟨809, 813, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_115 :
    b5bl_02_odBoxOk 6
      ⟨813, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_116 :
    b5bl_02_odBoxOk 6
      ⟨817, 825, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_117 :
    b5bl_02_odBoxOk 6
      ⟨825, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_118 :
    b5bl_02_odBoxOk 6
      ⟨833, 841, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_119 :
    b5bl_02_odBoxOk 6
      ⟨841, 849, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_120 :
    b5bl_02_odBoxOk 6
      ⟨849, 857, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_121 :
    b5bl_02_odBoxOk 6
      ⟨857, 865, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_122 :
    b5bl_02_odBoxOk 6
      ⟨865, 873, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_123 :
    b5bl_02_odBoxOk 6
      ⟨873, 881, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_124 :
    b5bl_02_odBoxOk 6
      ⟨881, 889, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_125 :
    b5bl_02_odBoxOk 6
      ⟨889, 897, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_126 :
    b5bl_02_odBoxOk 6
      ⟨897, 905, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_127 :
    b5bl_02_odBoxOk 6
      ⟨905, 913, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_128 :
    b5bl_02_odBoxOk 6
      ⟨913, 921, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_129 :
    b5bl_02_odBoxOk 6
      ⟨921, 929, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_130 :
    b5bl_02_odBoxOk 6
      ⟨929, 937, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_131 :
    b5bl_02_odBoxOk 6
      ⟨937, 953, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_132 :
    b5bl_02_odBoxOk 6
      ⟨953, 969, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_133 :
    b5bl_02_odBoxOk 6
      ⟨969, 985, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_134 :
    b5bl_02_odBoxOk 6
      ⟨985, 1001, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_135 :
    b5bl_02_odBoxOk 6
      ⟨1001, 1017, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_136 :
    b5bl_02_odBoxOk 6
      ⟨1017, 1033, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_137 :
    b5bl_02_odBoxOk 6
      ⟨1033, 1049, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_138 :
    b5bl_02_odBoxOk 6
      ⟨1049, 1065, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_139 :
    b5bl_02_odBoxOk 6
      ⟨1065, 1081, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_140 :
    b5bl_02_odBoxOk 6
      ⟨1081, 1097, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_141 :
    b5bl_02_odBoxOk 6
      ⟨1097, 1113, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_142 :
    b5bl_02_odBoxOk 6
      ⟨1113, 1129, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_143 :
    b5bl_02_odBoxOk 6
      ⟨1129, 1145, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_144 :
    b5bl_02_odBoxOk 6
      ⟨1145, 1161, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_145 :
    b5bl_02_odBoxOk 6
      ⟨1161, 1177, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_146 :
    b5bl_02_odBoxOk 6
      ⟨1177, 1193, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_147 :
    b5bl_02_odBoxOk 6
      ⟨1193, 1225, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_148 :
    b5bl_02_odBoxOk 6
      ⟨1225, 1257, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_149 :
    b5bl_02_odBoxOk 6
      ⟨1257, 1289, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_150 :
    b5bl_02_odBoxOk 6
      ⟨1289, 1321, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_151 :
    b5bl_02_odBoxOk 6
      ⟨1321, 1353, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_152 :
    b5bl_02_odBoxOk 6
      ⟨1353, 1385, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_153 :
    b5bl_02_odBoxOk 6
      ⟨1385, 1417, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_154 :
    b5bl_02_odBoxOk 6
      ⟨1417, 1449, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_155 :
    b5bl_02_odBoxOk 6
      ⟨1449, 1481, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_156 :
    b5bl_02_odBoxOk 6
      ⟨1481, 1513, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_157 :
    b5bl_02_odBoxOk 6
      ⟨1513, 1545, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_158 :
    b5bl_02_odBoxOk 6
      ⟨1545, 1577, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_159 :
    b5bl_02_odBoxOk 6
      ⟨1577, 1609, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_160 :
    b5bl_02_odBoxOk 6
      ⟨1609, 1641, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_161 :
    b5bl_02_odBoxOk 6
      ⟨1641, 1673, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_162 :
    b5bl_02_odBoxOk 6
      ⟨1673, 1705, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_163 :
    b5bl_02_odBoxOk 6
      ⟨1705, 1737, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_164 :
    b5bl_02_odBoxOk 6
      ⟨1737, 1801, 64, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_165 :
    b5bl_02_odBoxOk 6
      ⟨1801, 1865, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_166 :
    b5bl_02_odBoxOk 6
      ⟨1865, 1929, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_167 :
    b5bl_02_odBoxOk 6
      ⟨1929, 1993, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_168 :
    b5bl_02_odBoxOk 6
      ⟨1993, 2057, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_169 :
    b5bl_02_odBoxOk 6
      ⟨2057, 2121, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_170 :
    b5bl_02_odBoxOk 6
      ⟨2121, 2185, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_171 :
    b5bl_02_odBoxOk 6
      ⟨2185, 2249, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_172 :
    b5bl_02_odBoxOk 6
      ⟨2249, 2313, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_173 :
    b5bl_02_odBoxOk 6
      ⟨2313, 2377, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_174 :
    b5bl_02_odBoxOk 6
      ⟨2377, 2441, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_175 :
    b5bl_02_odBoxOk 6
      ⟨2441, 2505, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_176 :
    b5bl_02_odBoxOk 6
      ⟨2505, 2569, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_177 :
    b5bl_02_odBoxOk 6
      ⟨2569, 2633, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_178 :
    b5bl_02_odBoxOk 6
      ⟨2633, 2697, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_179 :
    b5bl_02_odBoxOk 6
      ⟨2697, 2761, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_180 :
    b5bl_02_odBoxOk 6
      ⟨2761, 2825, 64, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_181 :
    b5bl_02_odBoxOk 6
      ⟨2825, 2953, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_182 :
    b5bl_02_odBoxOk 6
      ⟨2953, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 6
      48 1
      605 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 6
      48 1
      7 1 (b5bl_02_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_59 <|
  hr
private theorem b5bl_02_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 6
      48 1
      849 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 6
      48 1
      605 64 (b5bl_02_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_119 <|
  hr
private theorem b5bl_02_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 6
      48 1
      2761 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 6
      48 1
      849 64 (b5bl_02_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_179 <|
  hr
private theorem b5bl_02_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 6
      48 1
      2761 64 b5bl_02_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od6_182 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_02_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 6
      48 1
      7 1 b5bl_02_od6_boxes = true :=
  b5bl_02_od6_ok_s0 <|
  b5bl_02_od6_ok_s1 <|
  b5bl_02_od6_ok_s2 <|
  b5bl_02_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
