/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R101aababaaCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.517044]x[1.397375,1.397438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r1_01aababaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_01aababaa_od3_0 :
    b6r1_01aababaa_odBoxOk 3
      ⟨128, 129, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_1 :
    b6r1_01aababaa_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_2 :
    b6r1_01aababaa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_3 :
    b6r1_01aababaa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_4 :
    b6r1_01aababaa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_5 :
    b6r1_01aababaa_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_6 :
    b6r1_01aababaa_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_7 :
    b6r1_01aababaa_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_8 :
    b6r1_01aababaa_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_9 :
    b6r1_01aababaa_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_10 :
    b6r1_01aababaa_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_11 :
    b6r1_01aababaa_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_12 :
    b6r1_01aababaa_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_13 :
    b6r1_01aababaa_odBoxOk 3
      ⟨141, 142, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_14 :
    b6r1_01aababaa_odBoxOk 3
      ⟨284, 285, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_15 :
    b6r1_01aababaa_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_16 :
    b6r1_01aababaa_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_17 :
    b6r1_01aababaa_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_18 :
    b6r1_01aababaa_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_19 :
    b6r1_01aababaa_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_20 :
    b6r1_01aababaa_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_21 :
    b6r1_01aababaa_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_22 :
    b6r1_01aababaa_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_23 :
    b6r1_01aababaa_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_24 :
    b6r1_01aababaa_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_25 :
    b6r1_01aababaa_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_26 :
    b6r1_01aababaa_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_27 :
    b6r1_01aababaa_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_28 :
    b6r1_01aababaa_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_29 :
    b6r1_01aababaa_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_30 :
    b6r1_01aababaa_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_31 :
    b6r1_01aababaa_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_32 :
    b6r1_01aababaa_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_33 :
    b6r1_01aababaa_odBoxOk 3
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_34 :
    b6r1_01aababaa_odBoxOk 3
      ⟨592, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_35 :
    b6r1_01aababaa_odBoxOk 3
      ⟨593, 594, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_36 :
    b6r1_01aababaa_odBoxOk 3
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_37 :
    b6r1_01aababaa_odBoxOk 3
      ⟨595, 596, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_38 :
    b6r1_01aababaa_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_39 :
    b6r1_01aababaa_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_40 :
    b6r1_01aababaa_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_41 :
    b6r1_01aababaa_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_42 :
    b6r1_01aababaa_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_43 :
    b6r1_01aababaa_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_44 :
    b6r1_01aababaa_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_45 :
    b6r1_01aababaa_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_46 :
    b6r1_01aababaa_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_47 :
    b6r1_01aababaa_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_48 :
    b6r1_01aababaa_odBoxOk 3
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_49 :
    b6r1_01aababaa_odBoxOk 3
      ⟨607, 608, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_50 :
    b6r1_01aababaa_odBoxOk 3
      ⟨608, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_51 :
    b6r1_01aababaa_odBoxOk 3
      ⟨609, 611, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_52 :
    b6r1_01aababaa_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_53 :
    b6r1_01aababaa_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_54 :
    b6r1_01aababaa_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_55 :
    b6r1_01aababaa_odBoxOk 3
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_56 :
    b6r1_01aababaa_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_57 :
    b6r1_01aababaa_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_58 :
    b6r1_01aababaa_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_59 :
    b6r1_01aababaa_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_60 :
    b6r1_01aababaa_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_61 :
    b6r1_01aababaa_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_62 :
    b6r1_01aababaa_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_63 :
    b6r1_01aababaa_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_64 :
    b6r1_01aababaa_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_65 :
    b6r1_01aababaa_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_66 :
    b6r1_01aababaa_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_67 :
    b6r1_01aababaa_odBoxOk 3
      ⟨641, 645, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_68 :
    b6r1_01aababaa_odBoxOk 3
      ⟨645, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_69 :
    b6r1_01aababaa_odBoxOk 3
      ⟨649, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_70 :
    b6r1_01aababaa_odBoxOk 3
      ⟨653, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_71 :
    b6r1_01aababaa_odBoxOk 3
      ⟨657, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_72 :
    b6r1_01aababaa_odBoxOk 3
      ⟨661, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_73 :
    b6r1_01aababaa_odBoxOk 3
      ⟨665, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_74 :
    b6r1_01aababaa_odBoxOk 3
      ⟨669, 673, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_75 :
    b6r1_01aababaa_odBoxOk 3
      ⟨673, 677, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_76 :
    b6r1_01aababaa_odBoxOk 3
      ⟨677, 681, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_77 :
    b6r1_01aababaa_odBoxOk 3
      ⟨681, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_78 :
    b6r1_01aababaa_odBoxOk 3
      ⟨685, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_79 :
    b6r1_01aababaa_odBoxOk 3
      ⟨689, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_80 :
    b6r1_01aababaa_odBoxOk 3
      ⟨693, 697, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_81 :
    b6r1_01aababaa_odBoxOk 3
      ⟨697, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_82 :
    b6r1_01aababaa_odBoxOk 3
      ⟨701, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_83 :
    b6r1_01aababaa_odBoxOk 3
      ⟨705, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_84 :
    b6r1_01aababaa_odBoxOk 3
      ⟨709, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_85 :
    b6r1_01aababaa_odBoxOk 3
      ⟨713, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_86 :
    b6r1_01aababaa_odBoxOk 3
      ⟨717, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_87 :
    b6r1_01aababaa_odBoxOk 3
      ⟨721, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_88 :
    b6r1_01aababaa_odBoxOk 3
      ⟨725, 729, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_89 :
    b6r1_01aababaa_odBoxOk 3
      ⟨729, 733, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_90 :
    b6r1_01aababaa_odBoxOk 3
      ⟨733, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_91 :
    b6r1_01aababaa_odBoxOk 3
      ⟨737, 741, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_92 :
    b6r1_01aababaa_odBoxOk 3
      ⟨741, 745, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_93 :
    b6r1_01aababaa_odBoxOk 3
      ⟨745, 749, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_94 :
    b6r1_01aababaa_odBoxOk 3
      ⟨749, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_95 :
    b6r1_01aababaa_odBoxOk 3
      ⟨753, 757, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_96 :
    b6r1_01aababaa_odBoxOk 3
      ⟨757, 761, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_97 :
    b6r1_01aababaa_odBoxOk 3
      ⟨761, 765, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_98 :
    b6r1_01aababaa_odBoxOk 3
      ⟨765, 769, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_99 :
    b6r1_01aababaa_odBoxOk 3
      ⟨769, 773, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_100 :
    b6r1_01aababaa_odBoxOk 3
      ⟨773, 777, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_101 :
    b6r1_01aababaa_odBoxOk 3
      ⟨777, 781, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_102 :
    b6r1_01aababaa_odBoxOk 3
      ⟨781, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_103 :
    b6r1_01aababaa_odBoxOk 3
      ⟨785, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_104 :
    b6r1_01aababaa_odBoxOk 3
      ⟨789, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_105 :
    b6r1_01aababaa_odBoxOk 3
      ⟨793, 797, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_106 :
    b6r1_01aababaa_odBoxOk 3
      ⟨797, 801, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_107 :
    b6r1_01aababaa_odBoxOk 3
      ⟨801, 805, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_108 :
    b6r1_01aababaa_odBoxOk 3
      ⟨805, 809, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_109 :
    b6r1_01aababaa_odBoxOk 3
      ⟨809, 813, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_110 :
    b6r1_01aababaa_odBoxOk 3
      ⟨813, 817, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_111 :
    b6r1_01aababaa_odBoxOk 3
      ⟨817, 821, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_112 :
    b6r1_01aababaa_odBoxOk 3
      ⟨821, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_113 :
    b6r1_01aababaa_odBoxOk 3
      ⟨825, 829, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_114 :
    b6r1_01aababaa_odBoxOk 3
      ⟨829, 833, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_115 :
    b6r1_01aababaa_odBoxOk 3
      ⟨833, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_116 :
    b6r1_01aababaa_odBoxOk 3
      ⟨835, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_117 :
    b6r1_01aababaa_odBoxOk 3
      ⟨837, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_118 :
    b6r1_01aababaa_odBoxOk 3
      ⟨839, 841, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_119 :
    b6r1_01aababaa_odBoxOk 3
      ⟨841, 843, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_120 :
    b6r1_01aababaa_odBoxOk 3
      ⟨843, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_121 :
    b6r1_01aababaa_odBoxOk 3
      ⟨845, 847, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_122 :
    b6r1_01aababaa_odBoxOk 3
      ⟨847, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_123 :
    b6r1_01aababaa_odBoxOk 3
      ⟨849, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_124 :
    b6r1_01aababaa_odBoxOk 3
      ⟨851, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_125 :
    b6r1_01aababaa_odBoxOk 3
      ⟨853, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_126 :
    b6r1_01aababaa_odBoxOk 3
      ⟨855, 857, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_127 :
    b6r1_01aababaa_odBoxOk 3
      ⟨857, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_128 :
    b6r1_01aababaa_odBoxOk 3
      ⟨859, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_129 :
    b6r1_01aababaa_odBoxOk 3
      ⟨861, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_130 :
    b6r1_01aababaa_odBoxOk 3
      ⟨863, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_131 :
    b6r1_01aababaa_odBoxOk 3
      ⟨865, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_132 :
    b6r1_01aababaa_odBoxOk 3
      ⟨867, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_133 :
    b6r1_01aababaa_odBoxOk 3
      ⟨869, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_134 :
    b6r1_01aababaa_odBoxOk 3
      ⟨871, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_135 :
    b6r1_01aababaa_odBoxOk 3
      ⟨873, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_136 :
    b6r1_01aababaa_odBoxOk 3
      ⟨875, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_137 :
    b6r1_01aababaa_odBoxOk 3
      ⟨877, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_138 :
    b6r1_01aababaa_odBoxOk 3
      ⟨879, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_139 :
    b6r1_01aababaa_odBoxOk 3
      ⟨881, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_140 :
    b6r1_01aababaa_odBoxOk 3
      ⟨883, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_141 :
    b6r1_01aababaa_odBoxOk 3
      ⟨885, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_142 :
    b6r1_01aababaa_odBoxOk 3
      ⟨887, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_143 :
    b6r1_01aababaa_odBoxOk 3
      ⟨889, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_144 :
    b6r1_01aababaa_odBoxOk 3
      ⟨891, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_145 :
    b6r1_01aababaa_odBoxOk 3
      ⟨893, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_146 :
    b6r1_01aababaa_odBoxOk 3
      ⟨895, 897, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_147 :
    b6r1_01aababaa_odBoxOk 3
      ⟨897, 899, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_148 :
    b6r1_01aababaa_odBoxOk 3
      ⟨899, 901, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_149 :
    b6r1_01aababaa_odBoxOk 3
      ⟨901, 903, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_150 :
    b6r1_01aababaa_odBoxOk 3
      ⟨903, 905, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_151 :
    b6r1_01aababaa_odBoxOk 3
      ⟨905, 907, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_152 :
    b6r1_01aababaa_odBoxOk 3
      ⟨907, 909, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_153 :
    b6r1_01aababaa_odBoxOk 3
      ⟨909, 911, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_154 :
    b6r1_01aababaa_odBoxOk 3
      ⟨911, 913, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_155 :
    b6r1_01aababaa_odBoxOk 3
      ⟨913, 915, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_156 :
    b6r1_01aababaa_odBoxOk 3
      ⟨915, 917, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_157 :
    b6r1_01aababaa_odBoxOk 3
      ⟨917, 919, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_158 :
    b6r1_01aababaa_odBoxOk 3
      ⟨919, 921, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_159 :
    b6r1_01aababaa_odBoxOk 3
      ⟨921, 923, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_160 :
    b6r1_01aababaa_odBoxOk 3
      ⟨923, 925, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_161 :
    b6r1_01aababaa_odBoxOk 3
      ⟨925, 927, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_162 :
    b6r1_01aababaa_odBoxOk 3
      ⟨927, 929, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_163 :
    b6r1_01aababaa_odBoxOk 3
      ⟨929, 931, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_164 :
    b6r1_01aababaa_odBoxOk 3
      ⟨931, 933, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_165 :
    b6r1_01aababaa_odBoxOk 3
      ⟨933, 935, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_166 :
    b6r1_01aababaa_odBoxOk 3
      ⟨935, 937, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_167 :
    b6r1_01aababaa_odBoxOk 3
      ⟨937, 939, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_168 :
    b6r1_01aababaa_odBoxOk 3
      ⟨939, 941, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_169 :
    b6r1_01aababaa_odBoxOk 3
      ⟨941, 943, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_170 :
    b6r1_01aababaa_odBoxOk 3
      ⟨943, 945, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_171 :
    b6r1_01aababaa_odBoxOk 3
      ⟨945, 947, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_172 :
    b6r1_01aababaa_odBoxOk 3
      ⟨947, 949, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_173 :
    b6r1_01aababaa_odBoxOk 3
      ⟨949, 951, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_174 :
    b6r1_01aababaa_odBoxOk 3
      ⟨951, 953, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_175 :
    b6r1_01aababaa_odBoxOk 3
      ⟨953, 955, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_176 :
    b6r1_01aababaa_odBoxOk 3
      ⟨955, 957, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_177 :
    b6r1_01aababaa_odBoxOk 3
      ⟨957, 959, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_178 :
    b6r1_01aababaa_odBoxOk 3
      ⟨959, 961, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_179 :
    b6r1_01aababaa_odBoxOk 3
      ⟨961, 963, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_180 :
    b6r1_01aababaa_odBoxOk 3
      ⟨963, 965, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_181 :
    b6r1_01aababaa_odBoxOk 3
      ⟨965, 967, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_182 :
    b6r1_01aababaa_odBoxOk 3
      ⟨967, 969, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_183 :
    b6r1_01aababaa_odBoxOk 3
      ⟨969, 971, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_184 :
    b6r1_01aababaa_odBoxOk 3
      ⟨971, 973, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_185 :
    b6r1_01aababaa_odBoxOk 3
      ⟨973, 975, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_186 :
    b6r1_01aababaa_odBoxOk 3
      ⟨975, 977, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_187 :
    b6r1_01aababaa_odBoxOk 3
      ⟨977, 979, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_188 :
    b6r1_01aababaa_odBoxOk 3
      ⟨979, 981, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_189 :
    b6r1_01aababaa_odBoxOk 3
      ⟨981, 985, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_190 :
    b6r1_01aababaa_odBoxOk 3
      ⟨985, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_191 :
    b6r1_01aababaa_odBoxOk 3
      ⟨989, 993, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_192 :
    b6r1_01aababaa_odBoxOk 3
      ⟨993, 997, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_193 :
    b6r1_01aababaa_odBoxOk 3
      ⟨997, 1001, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_194 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1001, 1005, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_195 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1005, 1009, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_196 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1009, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_197 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1013, 1017, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_198 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1017, 1021, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_199 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1021, 1025, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_200 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1025, 1029, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_201 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1029, 1033, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_202 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1033, 1037, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_203 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1037, 1041, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_204 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1041, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_205 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1045, 1049, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_206 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1049, 1053, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_207 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1053, 1057, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_208 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1057, 1061, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_209 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1061, 1065, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_210 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1065, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_211 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1069, 1073, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_212 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1073, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_213 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1077, 1081, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_214 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1081, 1085, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_215 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1085, 1089, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_216 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1089, 1093, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_217 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1093, 1097, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_218 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1097, 1105, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_219 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1105, 1113, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_220 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1113, 1121, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_221 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1121, 1129, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_222 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1129, 1137, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_223 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1137, 1145, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_224 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1145, 1153, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_225 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1153, 1161, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_226 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1161, 1169, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_227 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1169, 1177, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_228 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1177, 1185, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_229 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1185, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_230 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1193, 1201, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_231 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1201, 1209, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_232 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1209, 1217, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_233 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1217, 1225, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_234 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1225, 1233, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_235 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1233, 1241, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_236 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1241, 1249, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_237 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1249, 1257, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_238 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1257, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_239 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1265, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_240 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1273, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_241 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1281, 1297, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_242 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1297, 1313, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_243 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1313, 1329, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_244 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1329, 1345, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_245 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1345, 1361, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_246 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1361, 1377, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_247 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1377, 1393, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_248 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1393, 1409, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_249 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1409, 1425, 128, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_250 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1425, 1441, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_251 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1441, 1457, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_252 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1457, 1473, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_253 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1473, 1489, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_254 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1489, 1505, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_255 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1505, 1521, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_256 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1521, 1537, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_257 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1537, 1553, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_258 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1553, 1569, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_259 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1569, 1585, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_260 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1585, 1617, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_261 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1617, 1649, 128, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_262 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1649, 1681, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_263 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1681, 1713, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_264 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1713, 1745, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_265 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1745, 1777, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_266 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1777, 1809, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_267 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1809, 1841, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_268 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1841, 1873, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_269 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1873, 1905, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_270 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1905, 1937, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_271 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1937, 1969, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_272 :
    b6r1_01aababaa_odBoxOk 3
      ⟨1969, 2001, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_273 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2001, 2033, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_274 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2033, 2065, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_275 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2065, 2097, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_276 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2097, 2129, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_277 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2129, 2193, 128, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_278 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2193, 2257, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_279 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2257, 2321, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_280 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2321, 2385, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_281 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2385, 2449, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_282 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2449, 2513, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_283 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2513, 2577, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_284 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2577, 2641, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_285 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2641, 2705, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_286 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2705, 2769, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_287 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2769, 2833, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_288 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2833, 2897, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_289 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2897, 2961, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_290 :
    b6r1_01aababaa_odBoxOk 3
      ⟨2961, 3025, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_291 :
    b6r1_01aababaa_odBoxOk 3
      ⟨3025, 3089, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_292 :
    b6r1_01aababaa_odBoxOk 3
      ⟨3089, 3153, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_293 :
    b6r1_01aababaa_odBoxOk 3
      ⟨3153, 3217, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_294 :
    b6r1_01aababaa_odBoxOk 3
      ⟨3217, 3281, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_295 :
    b6r1_01aababaa_odBoxOk 3
      ⟨3281, 3409, 128, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_296 :
    b6r1_01aababaa_odBoxOk 3
      ⟨3409, 3537, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_297 :
    b6r1_01aababaa_odBoxOk 3
      ⟨3537, 3665, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_298 :
    b6r1_01aababaa_odBoxOk 3
      ⟨3665, 3793, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_299 :
    b6r1_01aababaa_odBoxOk 3
      ⟨3793, 3921, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_300 :
    b6r1_01aababaa_odBoxOk 3
      ⟨3921, 4049, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_301 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4049, 4177, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_302 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4177, 4305, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_303 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4305, 4433, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_304 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4433, 4561, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_305 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4561, 4689, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_306 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4689, 4817, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_307 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4817, 4945, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_308 :
    b6r1_01aababaa_odBoxOk 3
      ⟨4945, 5073, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_309 :
    b6r1_01aababaa_odBoxOk 3
      ⟨5073, 5201, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_310 :
    b6r1_01aababaa_odBoxOk 3
      ⟨5201, 5329, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_311 :
    b6r1_01aababaa_odBoxOk 3
      ⟨5329, 5457, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_312 :
    b6r1_01aababaa_odBoxOk 3
      ⟨5457, 5585, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_313 :
    b6r1_01aababaa_odBoxOk 3
      ⟨5585, 5713, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_314 :
    b6r1_01aababaa_odBoxOk 3
      ⟨5713, 5969, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_315 :
    b6r1_01aababaa_odBoxOk 3
      ⟨5969, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      627 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      4 1 (b6r1_01aababaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_59 <|
  hr
private theorem b6r1_01aababaa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      843 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      627 128 (b6r1_01aababaa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_119 <|
  hr
private theorem b6r1_01aababaa_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      963 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      843 128 (b6r1_01aababaa_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_179 <|
  hr
private theorem b6r1_01aababaa_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      1273 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      963 128 (b6r1_01aababaa_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_239 <|
  hr
private theorem b6r1_01aababaa_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      3921 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      1273 128 (b6r1_01aababaa_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_299 <|
  hr
private theorem b6r1_01aababaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      3921 128 b6r1_01aababaa_od3_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od3_315 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_01aababaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 3
      48 1
      4 1 b6r1_01aababaa_od3_boxes = true :=
  b6r1_01aababaa_od3_ok_s0 <|
  b6r1_01aababaa_od3_ok_s1 <|
  b6r1_01aababaa_od3_ok_s2 <|
  b6r1_01aababaa_od3_ok_s3 <|
  b6r1_01aababaa_od3_ok_s4 <|
  b6r1_01aababaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
