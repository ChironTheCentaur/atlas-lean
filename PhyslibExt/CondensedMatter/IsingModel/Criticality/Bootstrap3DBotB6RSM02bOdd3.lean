/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02bCore

/-!
# Mixed Odd Chunk 3 for `[0.517563,0.517625]x[1.3997,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6rsm_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02b_od3_0 :
    b6rsm_02b_odBoxOk 3
      ⟨256, 257, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_1 :
    b6rsm_02b_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_2 :
    b6rsm_02b_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_3 :
    b6rsm_02b_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_4 :
    b6rsm_02b_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_5 :
    b6rsm_02b_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_6 :
    b6rsm_02b_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_7 :
    b6rsm_02b_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_8 :
    b6rsm_02b_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_9 :
    b6rsm_02b_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_10 :
    b6rsm_02b_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_11 :
    b6rsm_02b_odBoxOk 3
      ⟨277, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_12 :
    b6rsm_02b_odBoxOk 3
      ⟨279, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_13 :
    b6rsm_02b_odBoxOk 3
      ⟨281, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_14 :
    b6rsm_02b_odBoxOk 3
      ⟨283, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_15 :
    b6rsm_02b_odBoxOk 3
      ⟨285, 287, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_16 :
    b6rsm_02b_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_17 :
    b6rsm_02b_odBoxOk 3
      ⟨576, 577, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_18 :
    b6rsm_02b_odBoxOk 3
      ⟨577, 578, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_19 :
    b6rsm_02b_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_20 :
    b6rsm_02b_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_21 :
    b6rsm_02b_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_22 :
    b6rsm_02b_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_23 :
    b6rsm_02b_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_24 :
    b6rsm_02b_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_25 :
    b6rsm_02b_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_26 :
    b6rsm_02b_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_27 :
    b6rsm_02b_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_28 :
    b6rsm_02b_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_29 :
    b6rsm_02b_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_30 :
    b6rsm_02b_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_31 :
    b6rsm_02b_odBoxOk 3
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_32 :
    b6rsm_02b_odBoxOk 3
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_33 :
    b6rsm_02b_odBoxOk 3
      ⟨592, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_34 :
    b6rsm_02b_odBoxOk 3
      ⟨593, 594, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_35 :
    b6rsm_02b_odBoxOk 3
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_36 :
    b6rsm_02b_odBoxOk 3
      ⟨595, 596, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_37 :
    b6rsm_02b_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_38 :
    b6rsm_02b_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_39 :
    b6rsm_02b_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_40 :
    b6rsm_02b_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_41 :
    b6rsm_02b_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_42 :
    b6rsm_02b_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_43 :
    b6rsm_02b_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_44 :
    b6rsm_02b_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_45 :
    b6rsm_02b_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_46 :
    b6rsm_02b_odBoxOk 3
      ⟨605, 607, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_47 :
    b6rsm_02b_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_48 :
    b6rsm_02b_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_49 :
    b6rsm_02b_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_50 :
    b6rsm_02b_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_51 :
    b6rsm_02b_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_52 :
    b6rsm_02b_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_53 :
    b6rsm_02b_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_54 :
    b6rsm_02b_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_55 :
    b6rsm_02b_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_56 :
    b6rsm_02b_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_57 :
    b6rsm_02b_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_58 :
    b6rsm_02b_odBoxOk 3
      ⟨629, 633, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_59 :
    b6rsm_02b_odBoxOk 3
      ⟨633, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_60 :
    b6rsm_02b_odBoxOk 3
      ⟨637, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_61 :
    b6rsm_02b_odBoxOk 3
      ⟨641, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_62 :
    b6rsm_02b_odBoxOk 3
      ⟨645, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_63 :
    b6rsm_02b_odBoxOk 3
      ⟨649, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_64 :
    b6rsm_02b_odBoxOk 3
      ⟨653, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_65 :
    b6rsm_02b_odBoxOk 3
      ⟨657, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_66 :
    b6rsm_02b_odBoxOk 3
      ⟨661, 665, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_67 :
    b6rsm_02b_odBoxOk 3
      ⟨665, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_68 :
    b6rsm_02b_odBoxOk 3
      ⟨669, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_69 :
    b6rsm_02b_odBoxOk 3
      ⟨673, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_70 :
    b6rsm_02b_odBoxOk 3
      ⟨677, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_71 :
    b6rsm_02b_odBoxOk 3
      ⟨681, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_72 :
    b6rsm_02b_odBoxOk 3
      ⟨685, 689, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_73 :
    b6rsm_02b_odBoxOk 3
      ⟨689, 693, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_74 :
    b6rsm_02b_odBoxOk 3
      ⟨693, 697, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_75 :
    b6rsm_02b_odBoxOk 3
      ⟨697, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_76 :
    b6rsm_02b_odBoxOk 3
      ⟨701, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_77 :
    b6rsm_02b_odBoxOk 3
      ⟨705, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_78 :
    b6rsm_02b_odBoxOk 3
      ⟨709, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_79 :
    b6rsm_02b_odBoxOk 3
      ⟨713, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_80 :
    b6rsm_02b_odBoxOk 3
      ⟨717, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_81 :
    b6rsm_02b_odBoxOk 3
      ⟨721, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_82 :
    b6rsm_02b_odBoxOk 3
      ⟨725, 729, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_83 :
    b6rsm_02b_odBoxOk 3
      ⟨729, 733, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_84 :
    b6rsm_02b_odBoxOk 3
      ⟨733, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_85 :
    b6rsm_02b_odBoxOk 3
      ⟨737, 741, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_86 :
    b6rsm_02b_odBoxOk 3
      ⟨741, 745, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_87 :
    b6rsm_02b_odBoxOk 3
      ⟨745, 749, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_88 :
    b6rsm_02b_odBoxOk 3
      ⟨749, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_89 :
    b6rsm_02b_odBoxOk 3
      ⟨753, 757, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_90 :
    b6rsm_02b_odBoxOk 3
      ⟨757, 761, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_91 :
    b6rsm_02b_odBoxOk 3
      ⟨761, 765, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_92 :
    b6rsm_02b_odBoxOk 3
      ⟨765, 769, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_93 :
    b6rsm_02b_odBoxOk 3
      ⟨769, 773, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_94 :
    b6rsm_02b_odBoxOk 3
      ⟨773, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_95 :
    b6rsm_02b_odBoxOk 3
      ⟨777, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_96 :
    b6rsm_02b_odBoxOk 3
      ⟨781, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_97 :
    b6rsm_02b_odBoxOk 3
      ⟨785, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_98 :
    b6rsm_02b_odBoxOk 3
      ⟨789, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_99 :
    b6rsm_02b_odBoxOk 3
      ⟨793, 797, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_100 :
    b6rsm_02b_odBoxOk 3
      ⟨797, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_101 :
    b6rsm_02b_odBoxOk 3
      ⟨801, 805, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_102 :
    b6rsm_02b_odBoxOk 3
      ⟨805, 809, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_103 :
    b6rsm_02b_odBoxOk 3
      ⟨809, 813, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_104 :
    b6rsm_02b_odBoxOk 3
      ⟨813, 817, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_105 :
    b6rsm_02b_odBoxOk 3
      ⟨817, 821, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_106 :
    b6rsm_02b_odBoxOk 3
      ⟨821, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_107 :
    b6rsm_02b_odBoxOk 3
      ⟨825, 829, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_108 :
    b6rsm_02b_odBoxOk 3
      ⟨829, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_109 :
    b6rsm_02b_odBoxOk 3
      ⟨833, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_110 :
    b6rsm_02b_odBoxOk 3
      ⟨837, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_111 :
    b6rsm_02b_odBoxOk 3
      ⟨841, 845, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_112 :
    b6rsm_02b_odBoxOk 3
      ⟨845, 849, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_113 :
    b6rsm_02b_odBoxOk 3
      ⟨849, 853, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_114 :
    b6rsm_02b_odBoxOk 3
      ⟨853, 857, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_115 :
    b6rsm_02b_odBoxOk 3
      ⟨857, 861, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_116 :
    b6rsm_02b_odBoxOk 3
      ⟨861, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_117 :
    b6rsm_02b_odBoxOk 3
      ⟨869, 877, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_118 :
    b6rsm_02b_odBoxOk 3
      ⟨877, 885, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_119 :
    b6rsm_02b_odBoxOk 3
      ⟨885, 893, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_120 :
    b6rsm_02b_odBoxOk 3
      ⟨893, 901, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_121 :
    b6rsm_02b_odBoxOk 3
      ⟨901, 909, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_122 :
    b6rsm_02b_odBoxOk 3
      ⟨909, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_123 :
    b6rsm_02b_odBoxOk 3
      ⟨917, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_124 :
    b6rsm_02b_odBoxOk 3
      ⟨925, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_125 :
    b6rsm_02b_odBoxOk 3
      ⟨933, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_126 :
    b6rsm_02b_odBoxOk 3
      ⟨941, 949, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_127 :
    b6rsm_02b_odBoxOk 3
      ⟨949, 957, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_128 :
    b6rsm_02b_odBoxOk 3
      ⟨957, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_129 :
    b6rsm_02b_odBoxOk 3
      ⟨965, 981, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_130 :
    b6rsm_02b_odBoxOk 3
      ⟨981, 997, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_131 :
    b6rsm_02b_odBoxOk 3
      ⟨997, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_132 :
    b6rsm_02b_odBoxOk 3
      ⟨1013, 1029, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_133 :
    b6rsm_02b_odBoxOk 3
      ⟨1029, 1045, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_134 :
    b6rsm_02b_odBoxOk 3
      ⟨1045, 1061, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_135 :
    b6rsm_02b_odBoxOk 3
      ⟨1061, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_136 :
    b6rsm_02b_odBoxOk 3
      ⟨1077, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_137 :
    b6rsm_02b_odBoxOk 3
      ⟨1093, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_138 :
    b6rsm_02b_odBoxOk 3
      ⟨1109, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_139 :
    b6rsm_02b_odBoxOk 3
      ⟨1125, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_140 :
    b6rsm_02b_odBoxOk 3
      ⟨1141, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_141 :
    b6rsm_02b_odBoxOk 3
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_142 :
    b6rsm_02b_odBoxOk 3
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_143 :
    b6rsm_02b_odBoxOk 3
      ⟨1189, 1205, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_144 :
    b6rsm_02b_odBoxOk 3
      ⟨1205, 1237, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_145 :
    b6rsm_02b_odBoxOk 3
      ⟨1237, 1269, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_146 :
    b6rsm_02b_odBoxOk 3
      ⟨1269, 1301, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_147 :
    b6rsm_02b_odBoxOk 3
      ⟨1301, 1333, 128, 38, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_148 :
    b6rsm_02b_odBoxOk 3
      ⟨1333, 1365, 128, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_149 :
    b6rsm_02b_odBoxOk 3
      ⟨1365, 1397, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_150 :
    b6rsm_02b_odBoxOk 3
      ⟨1397, 1429, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_151 :
    b6rsm_02b_odBoxOk 3
      ⟨1429, 1461, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_152 :
    b6rsm_02b_odBoxOk 3
      ⟨1461, 1493, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_153 :
    b6rsm_02b_odBoxOk 3
      ⟨1493, 1525, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_154 :
    b6rsm_02b_odBoxOk 3
      ⟨1525, 1557, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_155 :
    b6rsm_02b_odBoxOk 3
      ⟨1557, 1589, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_156 :
    b6rsm_02b_odBoxOk 3
      ⟨1589, 1621, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_157 :
    b6rsm_02b_odBoxOk 3
      ⟨1621, 1653, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_158 :
    b6rsm_02b_odBoxOk 3
      ⟨1653, 1685, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_159 :
    b6rsm_02b_odBoxOk 3
      ⟨1685, 1749, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_160 :
    b6rsm_02b_odBoxOk 3
      ⟨1749, 1813, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_161 :
    b6rsm_02b_odBoxOk 3
      ⟨1813, 1877, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_162 :
    b6rsm_02b_odBoxOk 3
      ⟨1877, 1941, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_163 :
    b6rsm_02b_odBoxOk 3
      ⟨1941, 2005, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_164 :
    b6rsm_02b_odBoxOk 3
      ⟨2005, 2069, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_165 :
    b6rsm_02b_odBoxOk 3
      ⟨2069, 2133, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_166 :
    b6rsm_02b_odBoxOk 3
      ⟨2133, 2197, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_167 :
    b6rsm_02b_odBoxOk 3
      ⟨2197, 2261, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_168 :
    b6rsm_02b_odBoxOk 3
      ⟨2261, 2325, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_169 :
    b6rsm_02b_odBoxOk 3
      ⟨2325, 2389, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_170 :
    b6rsm_02b_odBoxOk 3
      ⟨2389, 2453, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_171 :
    b6rsm_02b_odBoxOk 3
      ⟨2453, 2581, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_172 :
    b6rsm_02b_odBoxOk 3
      ⟨2581, 2709, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_173 :
    b6rsm_02b_odBoxOk 3
      ⟨2709, 2837, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_174 :
    b6rsm_02b_odBoxOk 3
      ⟨2837, 2965, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_175 :
    b6rsm_02b_odBoxOk 3
      ⟨2965, 3093, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_176 :
    b6rsm_02b_odBoxOk 3
      ⟨3093, 3221, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_177 :
    b6rsm_02b_odBoxOk 3
      ⟨3221, 3349, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_178 :
    b6rsm_02b_odBoxOk 3
      ⟨3349, 3477, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_179 :
    b6rsm_02b_odBoxOk 3
      ⟨3477, 3605, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_180 :
    b6rsm_02b_odBoxOk 3
      ⟨3605, 3733, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_181 :
    b6rsm_02b_odBoxOk 3
      ⟨3733, 3989, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_182 :
    b6rsm_02b_odBoxOk 3
      ⟨3989, 4245, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_183 :
    b6rsm_02b_odBoxOk 3
      ⟨4245, 4501, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_184 :
    b6rsm_02b_odBoxOk 3
      ⟨4501, 4757, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_185 :
    b6rsm_02b_odBoxOk 3
      ⟨4757, 5013, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_186 :
    b6rsm_02b_odBoxOk 3
      ⟨5013, 5269, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_187 :
    b6rsm_02b_odBoxOk 3
      ⟨5269, 5525, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_188 :
    b6rsm_02b_odBoxOk 3
      ⟨5525, 5781, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_189 :
    b6rsm_02b_odBoxOk 3
      ⟨5781, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 3
      48 1
      637 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 3
      48 1
      4 1 (b6rsm_02b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_59 <|
  hr
private theorem b6rsm_02b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 3
      48 1
      893 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 3
      48 1
      637 128 (b6rsm_02b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_119 <|
  hr
private theorem b6rsm_02b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 3
      48 1
      3605 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 3
      48 1
      893 128 (b6rsm_02b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_179 <|
  hr
private theorem b6rsm_02b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 3
      48 1
      3605 128 b6rsm_02b_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od3_189 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rsm_02b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 3
      48 1
      4 1 b6rsm_02b_od3_boxes = true :=
  b6rsm_02b_od3_ok_s0 <|
  b6rsm_02b_od3_ok_s1 <|
  b6rsm_02b_od3_ok_s2 <|
  b6rsm_02b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
