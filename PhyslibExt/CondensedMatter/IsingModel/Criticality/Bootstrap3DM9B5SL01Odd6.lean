/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9B5SL01Core

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.51675]x[1.378203,1.378906]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9b5sl_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9b5sl_01_od6_0 :
    m9b5sl_01_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_1 :
    m9b5sl_01_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_2 :
    m9b5sl_01_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_3 :
    m9b5sl_01_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_4 :
    m9b5sl_01_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_5 :
    m9b5sl_01_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_6 :
    m9b5sl_01_odBoxOk 6
      ⟨118, 119, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_7 :
    m9b5sl_01_odBoxOk 6
      ⟨238, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_8 :
    m9b5sl_01_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_9 :
    m9b5sl_01_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_10 :
    m9b5sl_01_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_11 :
    m9b5sl_01_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_12 :
    m9b5sl_01_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_13 :
    m9b5sl_01_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_14 :
    m9b5sl_01_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_15 :
    m9b5sl_01_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_16 :
    m9b5sl_01_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_17 :
    m9b5sl_01_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_18 :
    m9b5sl_01_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_19 :
    m9b5sl_01_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_20 :
    m9b5sl_01_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_21 :
    m9b5sl_01_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_22 :
    m9b5sl_01_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_23 :
    m9b5sl_01_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_24 :
    m9b5sl_01_odBoxOk 6
      ⟨497, 499, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_25 :
    m9b5sl_01_odBoxOk 6
      ⟨499, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_26 :
    m9b5sl_01_odBoxOk 6
      ⟨501, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_27 :
    m9b5sl_01_odBoxOk 6
      ⟨503, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_28 :
    m9b5sl_01_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_29 :
    m9b5sl_01_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_30 :
    m9b5sl_01_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_31 :
    m9b5sl_01_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_32 :
    m9b5sl_01_odBoxOk 6
      ⟨513, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_33 :
    m9b5sl_01_odBoxOk 6
      ⟨517, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_34 :
    m9b5sl_01_odBoxOk 6
      ⟨521, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_35 :
    m9b5sl_01_odBoxOk 6
      ⟨525, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_36 :
    m9b5sl_01_odBoxOk 6
      ⟨529, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_37 :
    m9b5sl_01_odBoxOk 6
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_38 :
    m9b5sl_01_odBoxOk 6
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_39 :
    m9b5sl_01_odBoxOk 6
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_40 :
    m9b5sl_01_odBoxOk 6
      ⟨545, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_41 :
    m9b5sl_01_odBoxOk 6
      ⟨549, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_42 :
    m9b5sl_01_odBoxOk 6
      ⟨553, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_43 :
    m9b5sl_01_odBoxOk 6
      ⟨557, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_44 :
    m9b5sl_01_odBoxOk 6
      ⟨561, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_45 :
    m9b5sl_01_odBoxOk 6
      ⟨565, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_46 :
    m9b5sl_01_odBoxOk 6
      ⟨569, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_47 :
    m9b5sl_01_odBoxOk 6
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_48 :
    m9b5sl_01_odBoxOk 6
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_49 :
    m9b5sl_01_odBoxOk 6
      ⟨581, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_50 :
    m9b5sl_01_odBoxOk 6
      ⟨585, 593, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_51 :
    m9b5sl_01_odBoxOk 6
      ⟨593, 601, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_52 :
    m9b5sl_01_odBoxOk 6
      ⟨601, 609, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_53 :
    m9b5sl_01_odBoxOk 6
      ⟨609, 617, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_54 :
    m9b5sl_01_odBoxOk 6
      ⟨617, 625, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_55 :
    m9b5sl_01_odBoxOk 6
      ⟨625, 633, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_56 :
    m9b5sl_01_odBoxOk 6
      ⟨633, 641, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_57 :
    m9b5sl_01_odBoxOk 6
      ⟨641, 645, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_58 :
    m9b5sl_01_odBoxOk 6
      ⟨645, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_59 :
    m9b5sl_01_odBoxOk 6
      ⟨649, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_60 :
    m9b5sl_01_odBoxOk 6
      ⟨653, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_61 :
    m9b5sl_01_odBoxOk 6
      ⟨657, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_62 :
    m9b5sl_01_odBoxOk 6
      ⟨661, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_63 :
    m9b5sl_01_odBoxOk 6
      ⟨665, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_64 :
    m9b5sl_01_odBoxOk 6
      ⟨669, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_65 :
    m9b5sl_01_odBoxOk 6
      ⟨673, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_66 :
    m9b5sl_01_odBoxOk 6
      ⟨677, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_67 :
    m9b5sl_01_odBoxOk 6
      ⟨681, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_68 :
    m9b5sl_01_odBoxOk 6
      ⟨685, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_69 :
    m9b5sl_01_odBoxOk 6
      ⟨689, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_70 :
    m9b5sl_01_odBoxOk 6
      ⟨693, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_71 :
    m9b5sl_01_odBoxOk 6
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_72 :
    m9b5sl_01_odBoxOk 6
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_73 :
    m9b5sl_01_odBoxOk 6
      ⟨705, 709, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_74 :
    m9b5sl_01_odBoxOk 6
      ⟨709, 713, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_75 :
    m9b5sl_01_odBoxOk 6
      ⟨713, 717, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_76 :
    m9b5sl_01_odBoxOk 6
      ⟨717, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_77 :
    m9b5sl_01_odBoxOk 6
      ⟨721, 725, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_78 :
    m9b5sl_01_odBoxOk 6
      ⟨725, 729, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_79 :
    m9b5sl_01_odBoxOk 6
      ⟨729, 733, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_80 :
    m9b5sl_01_odBoxOk 6
      ⟨733, 737, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_81 :
    m9b5sl_01_odBoxOk 6
      ⟨737, 741, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_82 :
    m9b5sl_01_odBoxOk 6
      ⟨741, 745, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_83 :
    m9b5sl_01_odBoxOk 6
      ⟨745, 749, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_84 :
    m9b5sl_01_odBoxOk 6
      ⟨749, 753, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_85 :
    m9b5sl_01_odBoxOk 6
      ⟨753, 757, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_86 :
    m9b5sl_01_odBoxOk 6
      ⟨757, 761, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_87 :
    m9b5sl_01_odBoxOk 6
      ⟨761, 765, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_88 :
    m9b5sl_01_odBoxOk 6
      ⟨765, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_89 :
    m9b5sl_01_odBoxOk 6
      ⟨769, 773, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_90 :
    m9b5sl_01_odBoxOk 6
      ⟨773, 777, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_91 :
    m9b5sl_01_odBoxOk 6
      ⟨777, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_92 :
    m9b5sl_01_odBoxOk 6
      ⟨781, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_93 :
    m9b5sl_01_odBoxOk 6
      ⟨785, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_94 :
    m9b5sl_01_odBoxOk 6
      ⟨789, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_95 :
    m9b5sl_01_odBoxOk 6
      ⟨793, 797, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_96 :
    m9b5sl_01_odBoxOk 6
      ⟨797, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_97 :
    m9b5sl_01_odBoxOk 6
      ⟨801, 809, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_98 :
    m9b5sl_01_odBoxOk 6
      ⟨809, 817, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_99 :
    m9b5sl_01_odBoxOk 6
      ⟨817, 825, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_100 :
    m9b5sl_01_odBoxOk 6
      ⟨825, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_101 :
    m9b5sl_01_odBoxOk 6
      ⟨833, 841, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_102 :
    m9b5sl_01_odBoxOk 6
      ⟨841, 849, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_103 :
    m9b5sl_01_odBoxOk 6
      ⟨849, 857, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_104 :
    m9b5sl_01_odBoxOk 6
      ⟨857, 865, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_105 :
    m9b5sl_01_odBoxOk 6
      ⟨865, 873, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_106 :
    m9b5sl_01_odBoxOk 6
      ⟨873, 881, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_107 :
    m9b5sl_01_odBoxOk 6
      ⟨881, 889, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_108 :
    m9b5sl_01_odBoxOk 6
      ⟨889, 897, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_109 :
    m9b5sl_01_odBoxOk 6
      ⟨897, 905, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_110 :
    m9b5sl_01_odBoxOk 6
      ⟨905, 921, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_111 :
    m9b5sl_01_odBoxOk 6
      ⟨921, 937, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_112 :
    m9b5sl_01_odBoxOk 6
      ⟨937, 953, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_113 :
    m9b5sl_01_odBoxOk 6
      ⟨953, 969, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_114 :
    m9b5sl_01_odBoxOk 6
      ⟨969, 985, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_115 :
    m9b5sl_01_odBoxOk 6
      ⟨985, 1001, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_116 :
    m9b5sl_01_odBoxOk 6
      ⟨1001, 1017, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_117 :
    m9b5sl_01_odBoxOk 6
      ⟨1017, 1033, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_118 :
    m9b5sl_01_odBoxOk 6
      ⟨1033, 1049, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_119 :
    m9b5sl_01_odBoxOk 6
      ⟨1049, 1065, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_120 :
    m9b5sl_01_odBoxOk 6
      ⟨1065, 1081, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_121 :
    m9b5sl_01_odBoxOk 6
      ⟨1081, 1097, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_122 :
    m9b5sl_01_odBoxOk 6
      ⟨1097, 1113, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_123 :
    m9b5sl_01_odBoxOk 6
      ⟨1113, 1145, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_124 :
    m9b5sl_01_odBoxOk 6
      ⟨1145, 1177, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_125 :
    m9b5sl_01_odBoxOk 6
      ⟨1177, 1209, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_126 :
    m9b5sl_01_odBoxOk 6
      ⟨1209, 1241, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_127 :
    m9b5sl_01_odBoxOk 6
      ⟨1241, 1273, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_128 :
    m9b5sl_01_odBoxOk 6
      ⟨1273, 1305, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_129 :
    m9b5sl_01_odBoxOk 6
      ⟨1305, 1337, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_130 :
    m9b5sl_01_odBoxOk 6
      ⟨1337, 1369, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_131 :
    m9b5sl_01_odBoxOk 6
      ⟨1369, 1401, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_132 :
    m9b5sl_01_odBoxOk 6
      ⟨1401, 1433, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_133 :
    m9b5sl_01_odBoxOk 6
      ⟨1433, 1465, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_134 :
    m9b5sl_01_odBoxOk 6
      ⟨1465, 1497, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_135 :
    m9b5sl_01_odBoxOk 6
      ⟨1497, 1529, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_136 :
    m9b5sl_01_odBoxOk 6
      ⟨1529, 1561, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_137 :
    m9b5sl_01_odBoxOk 6
      ⟨1561, 1625, 64, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_138 :
    m9b5sl_01_odBoxOk 6
      ⟨1625, 1689, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_139 :
    m9b5sl_01_odBoxOk 6
      ⟨1689, 1753, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_140 :
    m9b5sl_01_odBoxOk 6
      ⟨1753, 1817, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_141 :
    m9b5sl_01_odBoxOk 6
      ⟨1817, 1881, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_142 :
    m9b5sl_01_odBoxOk 6
      ⟨1881, 1945, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_143 :
    m9b5sl_01_odBoxOk 6
      ⟨1945, 2009, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_144 :
    m9b5sl_01_odBoxOk 6
      ⟨2009, 2073, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_145 :
    m9b5sl_01_odBoxOk 6
      ⟨2073, 2137, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_146 :
    m9b5sl_01_odBoxOk 6
      ⟨2137, 2201, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_147 :
    m9b5sl_01_odBoxOk 6
      ⟨2201, 2265, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_148 :
    m9b5sl_01_odBoxOk 6
      ⟨2265, 2329, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_149 :
    m9b5sl_01_odBoxOk 6
      ⟨2329, 2393, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_150 :
    m9b5sl_01_odBoxOk 6
      ⟨2393, 2457, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_151 :
    m9b5sl_01_odBoxOk 6
      ⟨2457, 2521, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_152 :
    m9b5sl_01_odBoxOk 6
      ⟨2521, 2649, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_153 :
    m9b5sl_01_odBoxOk 6
      ⟨2649, 2777, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_154 :
    m9b5sl_01_odBoxOk 6
      ⟨2777, 2905, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_155 :
    m9b5sl_01_odBoxOk 6
      ⟨5810, 5977, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_156 :
    m9b5sl_01_odBoxOk 6
      ⟨5977, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_01_pPos m9b5sl_01_pNeg m9b5sl_01_pPosCol m9b5sl_01_pNegCol
      33056 33072 88205 88250 64000 6
      48 1
      653 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_01_pPos m9b5sl_01_pNeg m9b5sl_01_pPosCol m9b5sl_01_pNegCol
      33056 33072 88205 88250 64000 6
      48 1
      7 1 (m9b5sl_01_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_59 <|
  hr
private theorem m9b5sl_01_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_01_pPos m9b5sl_01_pNeg m9b5sl_01_pPosCol m9b5sl_01_pNegCol
      33056 33072 88205 88250 64000 6
      48 1
      1065 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_01_pPos m9b5sl_01_pNeg m9b5sl_01_pPosCol m9b5sl_01_pNegCol
      33056 33072 88205 88250 64000 6
      48 1
      653 64 (m9b5sl_01_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_119 <|
  hr
private theorem m9b5sl_01_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_01_pPos m9b5sl_01_pNeg m9b5sl_01_pPosCol m9b5sl_01_pNegCol
      33056 33072 88205 88250 64000 6
      48 1
      1065 64 m9b5sl_01_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od6_156 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9b5sl_01_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_01_pPos m9b5sl_01_pNeg m9b5sl_01_pPosCol m9b5sl_01_pNegCol
      33056 33072 88205 88250 64000 6
      48 1
      7 1 m9b5sl_01_od6_boxes = true :=
  m9b5sl_01_od6_ok_s0 <|
  m9b5sl_01_od6_ok_s1 <|
  m9b5sl_01_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
