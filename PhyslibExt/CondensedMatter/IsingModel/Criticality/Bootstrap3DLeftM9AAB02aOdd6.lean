/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB02aCore

/-!
# Mixed Odd Chunk 6 for `[0.515,0.5155]x[1.369375,1.370937]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9aab_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_02a_od6_0 :
    m9aab_02a_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_1 :
    m9aab_02a_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_2 :
    m9aab_02a_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_3 :
    m9aab_02a_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_4 :
    m9aab_02a_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_5 :
    m9aab_02a_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_6 :
    m9aab_02a_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_7 :
    m9aab_02a_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_8 :
    m9aab_02a_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_9 :
    m9aab_02a_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_10 :
    m9aab_02a_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_11 :
    m9aab_02a_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_12 :
    m9aab_02a_odBoxOk 6
      ⟨242, 243, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_13 :
    m9aab_02a_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_14 :
    m9aab_02a_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_15 :
    m9aab_02a_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_16 :
    m9aab_02a_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_17 :
    m9aab_02a_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_18 :
    m9aab_02a_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_19 :
    m9aab_02a_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_20 :
    m9aab_02a_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_21 :
    m9aab_02a_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_22 :
    m9aab_02a_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_23 :
    m9aab_02a_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_24 :
    m9aab_02a_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_25 :
    m9aab_02a_odBoxOk 6
      ⟨498, 499, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_26 :
    m9aab_02a_odBoxOk 6
      ⟨499, 501, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_27 :
    m9aab_02a_odBoxOk 6
      ⟨501, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_28 :
    m9aab_02a_odBoxOk 6
      ⟨503, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_29 :
    m9aab_02a_odBoxOk 6
      ⟨505, 507, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_30 :
    m9aab_02a_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_31 :
    m9aab_02a_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_32 :
    m9aab_02a_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_33 :
    m9aab_02a_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_34 :
    m9aab_02a_odBoxOk 6
      ⟨515, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_35 :
    m9aab_02a_odBoxOk 6
      ⟨517, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_36 :
    m9aab_02a_odBoxOk 6
      ⟨521, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_37 :
    m9aab_02a_odBoxOk 6
      ⟨525, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_38 :
    m9aab_02a_odBoxOk 6
      ⟨529, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_39 :
    m9aab_02a_odBoxOk 6
      ⟨533, 537, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_40 :
    m9aab_02a_odBoxOk 6
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_41 :
    m9aab_02a_odBoxOk 6
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_42 :
    m9aab_02a_odBoxOk 6
      ⟨545, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_43 :
    m9aab_02a_odBoxOk 6
      ⟨549, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_44 :
    m9aab_02a_odBoxOk 6
      ⟨553, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_45 :
    m9aab_02a_odBoxOk 6
      ⟨557, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_46 :
    m9aab_02a_odBoxOk 6
      ⟨561, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_47 :
    m9aab_02a_odBoxOk 6
      ⟨565, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_48 :
    m9aab_02a_odBoxOk 6
      ⟨569, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_49 :
    m9aab_02a_odBoxOk 6
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_50 :
    m9aab_02a_odBoxOk 6
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_51 :
    m9aab_02a_odBoxOk 6
      ⟨581, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_52 :
    m9aab_02a_odBoxOk 6
      ⟨585, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_53 :
    m9aab_02a_odBoxOk 6
      ⟨589, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_54 :
    m9aab_02a_odBoxOk 6
      ⟨593, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_55 :
    m9aab_02a_odBoxOk 6
      ⟨597, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_56 :
    m9aab_02a_odBoxOk 6
      ⟨601, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_57 :
    m9aab_02a_odBoxOk 6
      ⟨605, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_58 :
    m9aab_02a_odBoxOk 6
      ⟨609, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_59 :
    m9aab_02a_odBoxOk 6
      ⟨613, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_60 :
    m9aab_02a_odBoxOk 6
      ⟨617, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_61 :
    m9aab_02a_odBoxOk 6
      ⟨621, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_62 :
    m9aab_02a_odBoxOk 6
      ⟨625, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_63 :
    m9aab_02a_odBoxOk 6
      ⟨629, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_64 :
    m9aab_02a_odBoxOk 6
      ⟨633, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_65 :
    m9aab_02a_odBoxOk 6
      ⟨637, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_66 :
    m9aab_02a_odBoxOk 6
      ⟨641, 645, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_67 :
    m9aab_02a_odBoxOk 6
      ⟨645, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_68 :
    m9aab_02a_odBoxOk 6
      ⟨649, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_69 :
    m9aab_02a_odBoxOk 6
      ⟨653, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_70 :
    m9aab_02a_odBoxOk 6
      ⟨657, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_71 :
    m9aab_02a_odBoxOk 6
      ⟨661, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_72 :
    m9aab_02a_odBoxOk 6
      ⟨665, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_73 :
    m9aab_02a_odBoxOk 6
      ⟨669, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_74 :
    m9aab_02a_odBoxOk 6
      ⟨673, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_75 :
    m9aab_02a_odBoxOk 6
      ⟨677, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_76 :
    m9aab_02a_odBoxOk 6
      ⟨681, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_77 :
    m9aab_02a_odBoxOk 6
      ⟨685, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_78 :
    m9aab_02a_odBoxOk 6
      ⟨689, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_79 :
    m9aab_02a_odBoxOk 6
      ⟨693, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_80 :
    m9aab_02a_odBoxOk 6
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_81 :
    m9aab_02a_odBoxOk 6
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_82 :
    m9aab_02a_odBoxOk 6
      ⟨705, 709, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_83 :
    m9aab_02a_odBoxOk 6
      ⟨709, 713, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_84 :
    m9aab_02a_odBoxOk 6
      ⟨713, 717, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_85 :
    m9aab_02a_odBoxOk 6
      ⟨717, 721, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_86 :
    m9aab_02a_odBoxOk 6
      ⟨721, 725, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_87 :
    m9aab_02a_odBoxOk 6
      ⟨725, 729, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_88 :
    m9aab_02a_odBoxOk 6
      ⟨729, 733, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_89 :
    m9aab_02a_odBoxOk 6
      ⟨733, 737, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_90 :
    m9aab_02a_odBoxOk 6
      ⟨737, 741, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_91 :
    m9aab_02a_odBoxOk 6
      ⟨741, 745, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_92 :
    m9aab_02a_odBoxOk 6
      ⟨745, 749, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_93 :
    m9aab_02a_odBoxOk 6
      ⟨749, 753, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_94 :
    m9aab_02a_odBoxOk 6
      ⟨753, 757, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_95 :
    m9aab_02a_odBoxOk 6
      ⟨757, 761, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_96 :
    m9aab_02a_odBoxOk 6
      ⟨761, 765, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_97 :
    m9aab_02a_odBoxOk 6
      ⟨765, 769, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_98 :
    m9aab_02a_odBoxOk 6
      ⟨769, 773, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_99 :
    m9aab_02a_odBoxOk 6
      ⟨773, 777, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_100 :
    m9aab_02a_odBoxOk 6
      ⟨777, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_101 :
    m9aab_02a_odBoxOk 6
      ⟨781, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_102 :
    m9aab_02a_odBoxOk 6
      ⟨785, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_103 :
    m9aab_02a_odBoxOk 6
      ⟨789, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_104 :
    m9aab_02a_odBoxOk 6
      ⟨793, 797, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_105 :
    m9aab_02a_odBoxOk 6
      ⟨797, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_106 :
    m9aab_02a_odBoxOk 6
      ⟨801, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_107 :
    m9aab_02a_odBoxOk 6
      ⟨805, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_108 :
    m9aab_02a_odBoxOk 6
      ⟨809, 813, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_109 :
    m9aab_02a_odBoxOk 6
      ⟨813, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_110 :
    m9aab_02a_odBoxOk 6
      ⟨817, 825, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_111 :
    m9aab_02a_odBoxOk 6
      ⟨825, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_112 :
    m9aab_02a_odBoxOk 6
      ⟨833, 841, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_113 :
    m9aab_02a_odBoxOk 6
      ⟨841, 849, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_114 :
    m9aab_02a_odBoxOk 6
      ⟨849, 857, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_115 :
    m9aab_02a_odBoxOk 6
      ⟨857, 865, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_116 :
    m9aab_02a_odBoxOk 6
      ⟨865, 873, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_117 :
    m9aab_02a_odBoxOk 6
      ⟨873, 881, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_118 :
    m9aab_02a_odBoxOk 6
      ⟨881, 889, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_119 :
    m9aab_02a_odBoxOk 6
      ⟨889, 897, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_120 :
    m9aab_02a_odBoxOk 6
      ⟨897, 905, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_121 :
    m9aab_02a_odBoxOk 6
      ⟨905, 913, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_122 :
    m9aab_02a_odBoxOk 6
      ⟨913, 921, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_123 :
    m9aab_02a_odBoxOk 6
      ⟨921, 929, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_124 :
    m9aab_02a_odBoxOk 6
      ⟨929, 945, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_125 :
    m9aab_02a_odBoxOk 6
      ⟨945, 961, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_126 :
    m9aab_02a_odBoxOk 6
      ⟨961, 977, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_127 :
    m9aab_02a_odBoxOk 6
      ⟨977, 993, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_128 :
    m9aab_02a_odBoxOk 6
      ⟨993, 1009, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_129 :
    m9aab_02a_odBoxOk 6
      ⟨1009, 1025, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_130 :
    m9aab_02a_odBoxOk 6
      ⟨1025, 1041, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_131 :
    m9aab_02a_odBoxOk 6
      ⟨1041, 1057, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_132 :
    m9aab_02a_odBoxOk 6
      ⟨1057, 1073, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_133 :
    m9aab_02a_odBoxOk 6
      ⟨1073, 1089, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_134 :
    m9aab_02a_odBoxOk 6
      ⟨1089, 1105, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_135 :
    m9aab_02a_odBoxOk 6
      ⟨1105, 1121, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_136 :
    m9aab_02a_odBoxOk 6
      ⟨1121, 1137, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_137 :
    m9aab_02a_odBoxOk 6
      ⟨1137, 1153, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_138 :
    m9aab_02a_odBoxOk 6
      ⟨1153, 1169, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_139 :
    m9aab_02a_odBoxOk 6
      ⟨1169, 1185, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_140 :
    m9aab_02a_odBoxOk 6
      ⟨1185, 1217, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_141 :
    m9aab_02a_odBoxOk 6
      ⟨1217, 1249, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_142 :
    m9aab_02a_odBoxOk 6
      ⟨1249, 1281, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_143 :
    m9aab_02a_odBoxOk 6
      ⟨1281, 1313, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_144 :
    m9aab_02a_odBoxOk 6
      ⟨1313, 1345, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_145 :
    m9aab_02a_odBoxOk 6
      ⟨1345, 1377, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_146 :
    m9aab_02a_odBoxOk 6
      ⟨1377, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_147 :
    m9aab_02a_odBoxOk 6
      ⟨1409, 1441, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_148 :
    m9aab_02a_odBoxOk 6
      ⟨1441, 1473, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_149 :
    m9aab_02a_odBoxOk 6
      ⟨1473, 1505, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_150 :
    m9aab_02a_odBoxOk 6
      ⟨1505, 1537, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_151 :
    m9aab_02a_odBoxOk 6
      ⟨1537, 1569, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_152 :
    m9aab_02a_odBoxOk 6
      ⟨1569, 1601, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_153 :
    m9aab_02a_odBoxOk 6
      ⟨1601, 1633, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_154 :
    m9aab_02a_odBoxOk 6
      ⟨1633, 1665, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_155 :
    m9aab_02a_odBoxOk 6
      ⟨1665, 1697, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_156 :
    m9aab_02a_odBoxOk 6
      ⟨1697, 1729, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_157 :
    m9aab_02a_odBoxOk 6
      ⟨1729, 1793, 64, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_158 :
    m9aab_02a_odBoxOk 6
      ⟨1793, 1857, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_159 :
    m9aab_02a_odBoxOk 6
      ⟨1857, 1921, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_160 :
    m9aab_02a_odBoxOk 6
      ⟨1921, 1985, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_161 :
    m9aab_02a_odBoxOk 6
      ⟨1985, 2049, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_162 :
    m9aab_02a_odBoxOk 6
      ⟨2049, 2113, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_163 :
    m9aab_02a_odBoxOk 6
      ⟨2113, 2177, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_164 :
    m9aab_02a_odBoxOk 6
      ⟨2177, 2241, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_165 :
    m9aab_02a_odBoxOk 6
      ⟨2241, 2305, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_166 :
    m9aab_02a_odBoxOk 6
      ⟨2305, 2369, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_167 :
    m9aab_02a_odBoxOk 6
      ⟨2369, 2433, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_168 :
    m9aab_02a_odBoxOk 6
      ⟨2433, 2497, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_169 :
    m9aab_02a_odBoxOk 6
      ⟨2497, 2561, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_170 :
    m9aab_02a_odBoxOk 6
      ⟨2561, 2625, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_171 :
    m9aab_02a_odBoxOk 6
      ⟨2625, 2689, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_172 :
    m9aab_02a_odBoxOk 6
      ⟨2689, 2753, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_173 :
    m9aab_02a_odBoxOk 6
      ⟨2753, 2817, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_174 :
    m9aab_02a_odBoxOk 6
      ⟨2817, 2881, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_175 :
    m9aab_02a_odBoxOk 6
      ⟨2881, 3009, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_176 :
    m9aab_02a_odBoxOk 6
      ⟨3009, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02a_pPos m9aab_02a_pNeg m9aab_02a_pPosCol m9aab_02a_pNegCol
      8240 8248 21910 21935 16000 6
      48 1
      617 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02a_pPos m9aab_02a_pNeg m9aab_02a_pPosCol m9aab_02a_pNegCol
      8240 8248 21910 21935 16000 6
      48 1
      7 1 (m9aab_02a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_59 <|
  hr
private theorem m9aab_02a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02a_pPos m9aab_02a_pNeg m9aab_02a_pPosCol m9aab_02a_pNegCol
      8240 8248 21910 21935 16000 6
      48 1
      897 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02a_pPos m9aab_02a_pNeg m9aab_02a_pPosCol m9aab_02a_pNegCol
      8240 8248 21910 21935 16000 6
      48 1
      617 64 (m9aab_02a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_119 <|
  hr
private theorem m9aab_02a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02a_pPos m9aab_02a_pNeg m9aab_02a_pPosCol m9aab_02a_pNegCol
      8240 8248 21910 21935 16000 6
      48 1
      897 64 m9aab_02a_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02a_od6_176 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_02a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02a_pPos m9aab_02a_pNeg m9aab_02a_pPosCol m9aab_02a_pNegCol
      8240 8248 21910 21935 16000 6
      48 1
      7 1 m9aab_02a_od6_boxes = true :=
  m9aab_02a_od6_ok_s0 <|
  m9aab_02a_od6_ok_s1 <|
  m9aab_02a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
