/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C01bCore

/-!
# Mixed Odd Chunk 3 for `[0.517175,0.51735]x[1.3988,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r4c_01b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_01b_od3_0 :
    b6r4c_01b_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_1 :
    b6r4c_01b_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_2 :
    b6r4c_01b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_3 :
    b6r4c_01b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_4 :
    b6r4c_01b_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_5 :
    b6r4c_01b_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_6 :
    b6r4c_01b_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_7 :
    b6r4c_01b_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_8 :
    b6r4c_01b_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_9 :
    b6r4c_01b_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_10 :
    b6r4c_01b_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_11 :
    b6r4c_01b_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_12 :
    b6r4c_01b_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_13 :
    b6r4c_01b_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_14 :
    b6r4c_01b_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_15 :
    b6r4c_01b_odBoxOk 3
      ⟨143, 144, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_16 :
    b6r4c_01b_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_17 :
    b6r4c_01b_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_18 :
    b6r4c_01b_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_19 :
    b6r4c_01b_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_20 :
    b6r4c_01b_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_21 :
    b6r4c_01b_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_22 :
    b6r4c_01b_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_23 :
    b6r4c_01b_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_24 :
    b6r4c_01b_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_25 :
    b6r4c_01b_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_26 :
    b6r4c_01b_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_27 :
    b6r4c_01b_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_28 :
    b6r4c_01b_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_29 :
    b6r4c_01b_odBoxOk 3
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_30 :
    b6r4c_01b_odBoxOk 3
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_31 :
    b6r4c_01b_odBoxOk 3
      ⟨592, 593, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_32 :
    b6r4c_01b_odBoxOk 3
      ⟨593, 594, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_33 :
    b6r4c_01b_odBoxOk 3
      ⟨594, 595, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_34 :
    b6r4c_01b_odBoxOk 3
      ⟨595, 596, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_35 :
    b6r4c_01b_odBoxOk 3
      ⟨596, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_36 :
    b6r4c_01b_odBoxOk 3
      ⟨597, 598, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_37 :
    b6r4c_01b_odBoxOk 3
      ⟨598, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_38 :
    b6r4c_01b_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_39 :
    b6r4c_01b_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_40 :
    b6r4c_01b_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_41 :
    b6r4c_01b_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_42 :
    b6r4c_01b_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_43 :
    b6r4c_01b_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_44 :
    b6r4c_01b_odBoxOk 3
      ⟨605, 607, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_45 :
    b6r4c_01b_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_46 :
    b6r4c_01b_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_47 :
    b6r4c_01b_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_48 :
    b6r4c_01b_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_49 :
    b6r4c_01b_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_50 :
    b6r4c_01b_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_51 :
    b6r4c_01b_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_52 :
    b6r4c_01b_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_53 :
    b6r4c_01b_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_54 :
    b6r4c_01b_odBoxOk 3
      ⟨625, 629, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_55 :
    b6r4c_01b_odBoxOk 3
      ⟨629, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_56 :
    b6r4c_01b_odBoxOk 3
      ⟨633, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_57 :
    b6r4c_01b_odBoxOk 3
      ⟨637, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_58 :
    b6r4c_01b_odBoxOk 3
      ⟨641, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_59 :
    b6r4c_01b_odBoxOk 3
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_60 :
    b6r4c_01b_odBoxOk 3
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_61 :
    b6r4c_01b_odBoxOk 3
      ⟨653, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_62 :
    b6r4c_01b_odBoxOk 3
      ⟨657, 661, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_63 :
    b6r4c_01b_odBoxOk 3
      ⟨661, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_64 :
    b6r4c_01b_odBoxOk 3
      ⟨665, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_65 :
    b6r4c_01b_odBoxOk 3
      ⟨669, 673, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_66 :
    b6r4c_01b_odBoxOk 3
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_67 :
    b6r4c_01b_odBoxOk 3
      ⟨677, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_68 :
    b6r4c_01b_odBoxOk 3
      ⟨685, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_69 :
    b6r4c_01b_odBoxOk 3
      ⟨693, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_70 :
    b6r4c_01b_odBoxOk 3
      ⟨701, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_71 :
    b6r4c_01b_odBoxOk 3
      ⟨709, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_72 :
    b6r4c_01b_odBoxOk 3
      ⟨717, 725, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_73 :
    b6r4c_01b_odBoxOk 3
      ⟨725, 733, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_74 :
    b6r4c_01b_odBoxOk 3
      ⟨733, 741, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_75 :
    b6r4c_01b_odBoxOk 3
      ⟨741, 749, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_76 :
    b6r4c_01b_odBoxOk 3
      ⟨749, 757, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_77 :
    b6r4c_01b_odBoxOk 3
      ⟨757, 765, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_78 :
    b6r4c_01b_odBoxOk 3
      ⟨765, 773, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_79 :
    b6r4c_01b_odBoxOk 3
      ⟨773, 781, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_80 :
    b6r4c_01b_odBoxOk 3
      ⟨781, 789, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_81 :
    b6r4c_01b_odBoxOk 3
      ⟨789, 797, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_82 :
    b6r4c_01b_odBoxOk 3
      ⟨797, 805, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_83 :
    b6r4c_01b_odBoxOk 3
      ⟨805, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_84 :
    b6r4c_01b_odBoxOk 3
      ⟨813, 821, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_85 :
    b6r4c_01b_odBoxOk 3
      ⟨821, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_86 :
    b6r4c_01b_odBoxOk 3
      ⟨829, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_87 :
    b6r4c_01b_odBoxOk 3
      ⟨837, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_88 :
    b6r4c_01b_odBoxOk 3
      ⟨845, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_89 :
    b6r4c_01b_odBoxOk 3
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_90 :
    b6r4c_01b_odBoxOk 3
      ⟨861, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_91 :
    b6r4c_01b_odBoxOk 3
      ⟨869, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_92 :
    b6r4c_01b_odBoxOk 3
      ⟨877, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_93 :
    b6r4c_01b_odBoxOk 3
      ⟨885, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_94 :
    b6r4c_01b_odBoxOk 3
      ⟨893, 901, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_95 :
    b6r4c_01b_odBoxOk 3
      ⟨901, 909, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_96 :
    b6r4c_01b_odBoxOk 3
      ⟨909, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_97 :
    b6r4c_01b_odBoxOk 3
      ⟨917, 925, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_98 :
    b6r4c_01b_odBoxOk 3
      ⟨925, 933, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_99 :
    b6r4c_01b_odBoxOk 3
      ⟨933, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_100 :
    b6r4c_01b_odBoxOk 3
      ⟨941, 949, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_101 :
    b6r4c_01b_odBoxOk 3
      ⟨949, 957, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_102 :
    b6r4c_01b_odBoxOk 3
      ⟨957, 965, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_103 :
    b6r4c_01b_odBoxOk 3
      ⟨965, 973, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_104 :
    b6r4c_01b_odBoxOk 3
      ⟨973, 981, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_105 :
    b6r4c_01b_odBoxOk 3
      ⟨981, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_106 :
    b6r4c_01b_odBoxOk 3
      ⟨989, 993, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_107 :
    b6r4c_01b_odBoxOk 3
      ⟨993, 997, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_108 :
    b6r4c_01b_odBoxOk 3
      ⟨997, 1001, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_109 :
    b6r4c_01b_odBoxOk 3
      ⟨1001, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_110 :
    b6r4c_01b_odBoxOk 3
      ⟨1005, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_111 :
    b6r4c_01b_odBoxOk 3
      ⟨1009, 1013, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_112 :
    b6r4c_01b_odBoxOk 3
      ⟨1013, 1017, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_113 :
    b6r4c_01b_odBoxOk 3
      ⟨1017, 1021, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_114 :
    b6r4c_01b_odBoxOk 3
      ⟨1021, 1025, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_115 :
    b6r4c_01b_odBoxOk 3
      ⟨1025, 1029, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_116 :
    b6r4c_01b_odBoxOk 3
      ⟨1029, 1033, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_117 :
    b6r4c_01b_odBoxOk 3
      ⟨1033, 1037, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_118 :
    b6r4c_01b_odBoxOk 3
      ⟨1037, 1041, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_119 :
    b6r4c_01b_odBoxOk 3
      ⟨1041, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_120 :
    b6r4c_01b_odBoxOk 3
      ⟨1045, 1049, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_121 :
    b6r4c_01b_odBoxOk 3
      ⟨1049, 1053, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_122 :
    b6r4c_01b_odBoxOk 3
      ⟨1053, 1057, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_123 :
    b6r4c_01b_odBoxOk 3
      ⟨1057, 1061, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_124 :
    b6r4c_01b_odBoxOk 3
      ⟨1061, 1063, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_125 :
    b6r4c_01b_odBoxOk 3
      ⟨1063, 1065, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_126 :
    b6r4c_01b_odBoxOk 3
      ⟨1065, 1067, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_127 :
    b6r4c_01b_odBoxOk 3
      ⟨1067, 1069, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_128 :
    b6r4c_01b_odBoxOk 3
      ⟨1069, 1071, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_129 :
    b6r4c_01b_odBoxOk 3
      ⟨1071, 1073, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_130 :
    b6r4c_01b_odBoxOk 3
      ⟨1073, 1075, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_131 :
    b6r4c_01b_odBoxOk 3
      ⟨1075, 1077, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_132 :
    b6r4c_01b_odBoxOk 3
      ⟨1077, 1079, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_133 :
    b6r4c_01b_odBoxOk 3
      ⟨1079, 1081, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_134 :
    b6r4c_01b_odBoxOk 3
      ⟨1081, 1083, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_135 :
    b6r4c_01b_odBoxOk 3
      ⟨1083, 1085, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_136 :
    b6r4c_01b_odBoxOk 3
      ⟨1085, 1087, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_137 :
    b6r4c_01b_odBoxOk 3
      ⟨1087, 1089, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_138 :
    b6r4c_01b_odBoxOk 3
      ⟨1089, 1091, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_139 :
    b6r4c_01b_odBoxOk 3
      ⟨1091, 1093, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_140 :
    b6r4c_01b_odBoxOk 3
      ⟨1093, 1095, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_141 :
    b6r4c_01b_odBoxOk 3
      ⟨1095, 1097, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_142 :
    b6r4c_01b_odBoxOk 3
      ⟨1097, 1099, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_143 :
    b6r4c_01b_odBoxOk 3
      ⟨1099, 1101, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_144 :
    b6r4c_01b_odBoxOk 3
      ⟨1101, 1103, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_145 :
    b6r4c_01b_odBoxOk 3
      ⟨1103, 1105, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_146 :
    b6r4c_01b_odBoxOk 3
      ⟨1105, 1107, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_147 :
    b6r4c_01b_odBoxOk 3
      ⟨1107, 1109, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_148 :
    b6r4c_01b_odBoxOk 3
      ⟨1109, 1111, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_149 :
    b6r4c_01b_odBoxOk 3
      ⟨1111, 1113, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_150 :
    b6r4c_01b_odBoxOk 3
      ⟨1113, 1115, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_151 :
    b6r4c_01b_odBoxOk 3
      ⟨1115, 1117, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_152 :
    b6r4c_01b_odBoxOk 3
      ⟨1117, 1119, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_153 :
    b6r4c_01b_odBoxOk 3
      ⟨1119, 1123, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_154 :
    b6r4c_01b_odBoxOk 3
      ⟨1123, 1127, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_155 :
    b6r4c_01b_odBoxOk 3
      ⟨1127, 1131, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_156 :
    b6r4c_01b_odBoxOk 3
      ⟨1131, 1135, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_157 :
    b6r4c_01b_odBoxOk 3
      ⟨1135, 1139, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_158 :
    b6r4c_01b_odBoxOk 3
      ⟨1139, 1143, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_159 :
    b6r4c_01b_odBoxOk 3
      ⟨1143, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_160 :
    b6r4c_01b_odBoxOk 3
      ⟨1147, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_161 :
    b6r4c_01b_odBoxOk 3
      ⟨1151, 1155, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_162 :
    b6r4c_01b_odBoxOk 3
      ⟨1155, 1159, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_163 :
    b6r4c_01b_odBoxOk 3
      ⟨1159, 1163, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_164 :
    b6r4c_01b_odBoxOk 3
      ⟨1163, 1167, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_165 :
    b6r4c_01b_odBoxOk 3
      ⟨1167, 1175, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_166 :
    b6r4c_01b_odBoxOk 3
      ⟨1175, 1183, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_167 :
    b6r4c_01b_odBoxOk 3
      ⟨1183, 1191, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_168 :
    b6r4c_01b_odBoxOk 3
      ⟨1191, 1199, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_169 :
    b6r4c_01b_odBoxOk 3
      ⟨1199, 1207, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_170 :
    b6r4c_01b_odBoxOk 3
      ⟨1207, 1215, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_171 :
    b6r4c_01b_odBoxOk 3
      ⟨1215, 1223, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_172 :
    b6r4c_01b_odBoxOk 3
      ⟨1223, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_173 :
    b6r4c_01b_odBoxOk 3
      ⟨1231, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_174 :
    b6r4c_01b_odBoxOk 3
      ⟨1239, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_175 :
    b6r4c_01b_odBoxOk 3
      ⟨1247, 1255, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_176 :
    b6r4c_01b_odBoxOk 3
      ⟨1255, 1263, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_177 :
    b6r4c_01b_odBoxOk 3
      ⟨1263, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_178 :
    b6r4c_01b_odBoxOk 3
      ⟨1271, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_179 :
    b6r4c_01b_odBoxOk 3
      ⟨1279, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_180 :
    b6r4c_01b_odBoxOk 3
      ⟨1287, 1303, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_181 :
    b6r4c_01b_odBoxOk 3
      ⟨1303, 1319, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_182 :
    b6r4c_01b_odBoxOk 3
      ⟨1319, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_183 :
    b6r4c_01b_odBoxOk 3
      ⟨1335, 1351, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_184 :
    b6r4c_01b_odBoxOk 3
      ⟨1351, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_185 :
    b6r4c_01b_odBoxOk 3
      ⟨1367, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_186 :
    b6r4c_01b_odBoxOk 3
      ⟨1383, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_187 :
    b6r4c_01b_odBoxOk 3
      ⟨1399, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_188 :
    b6r4c_01b_odBoxOk 3
      ⟨1415, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_189 :
    b6r4c_01b_odBoxOk 3
      ⟨1431, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_190 :
    b6r4c_01b_odBoxOk 3
      ⟨1447, 1463, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_191 :
    b6r4c_01b_odBoxOk 3
      ⟨1463, 1479, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_192 :
    b6r4c_01b_odBoxOk 3
      ⟨1479, 1495, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_193 :
    b6r4c_01b_odBoxOk 3
      ⟨1495, 1511, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_194 :
    b6r4c_01b_odBoxOk 3
      ⟨1511, 1527, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_195 :
    b6r4c_01b_odBoxOk 3
      ⟨1527, 1543, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_196 :
    b6r4c_01b_odBoxOk 3
      ⟨1543, 1575, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_197 :
    b6r4c_01b_odBoxOk 3
      ⟨1575, 1607, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_198 :
    b6r4c_01b_odBoxOk 3
      ⟨1607, 1639, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_199 :
    b6r4c_01b_odBoxOk 3
      ⟨1639, 1671, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_200 :
    b6r4c_01b_odBoxOk 3
      ⟨1671, 1703, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_201 :
    b6r4c_01b_odBoxOk 3
      ⟨1703, 1735, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_202 :
    b6r4c_01b_odBoxOk 3
      ⟨1735, 1767, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_203 :
    b6r4c_01b_odBoxOk 3
      ⟨1767, 1799, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_204 :
    b6r4c_01b_odBoxOk 3
      ⟨1799, 1831, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_205 :
    b6r4c_01b_odBoxOk 3
      ⟨1831, 1863, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_206 :
    b6r4c_01b_odBoxOk 3
      ⟨1863, 1895, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_207 :
    b6r4c_01b_odBoxOk 3
      ⟨1895, 1927, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_208 :
    b6r4c_01b_odBoxOk 3
      ⟨1927, 1959, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_209 :
    b6r4c_01b_odBoxOk 3
      ⟨1959, 1991, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_210 :
    b6r4c_01b_odBoxOk 3
      ⟨1991, 2023, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_211 :
    b6r4c_01b_odBoxOk 3
      ⟨2023, 2055, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_212 :
    b6r4c_01b_odBoxOk 3
      ⟨2055, 2119, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_213 :
    b6r4c_01b_odBoxOk 3
      ⟨2119, 2183, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_214 :
    b6r4c_01b_odBoxOk 3
      ⟨2183, 2247, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_215 :
    b6r4c_01b_odBoxOk 3
      ⟨2247, 2311, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_216 :
    b6r4c_01b_odBoxOk 3
      ⟨2311, 2375, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_217 :
    b6r4c_01b_odBoxOk 3
      ⟨2375, 2439, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_218 :
    b6r4c_01b_odBoxOk 3
      ⟨2439, 2503, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_219 :
    b6r4c_01b_odBoxOk 3
      ⟨2503, 2567, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_220 :
    b6r4c_01b_odBoxOk 3
      ⟨2567, 2631, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_221 :
    b6r4c_01b_odBoxOk 3
      ⟨2631, 2695, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_222 :
    b6r4c_01b_odBoxOk 3
      ⟨2695, 2759, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_223 :
    b6r4c_01b_odBoxOk 3
      ⟨2759, 2823, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_224 :
    b6r4c_01b_odBoxOk 3
      ⟨2823, 2887, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_225 :
    b6r4c_01b_odBoxOk 3
      ⟨2887, 2951, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_226 :
    b6r4c_01b_odBoxOk 3
      ⟨2951, 3015, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_227 :
    b6r4c_01b_odBoxOk 3
      ⟨3015, 3079, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_228 :
    b6r4c_01b_odBoxOk 3
      ⟨3079, 3143, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_229 :
    b6r4c_01b_odBoxOk 3
      ⟨3143, 3271, 128, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_230 :
    b6r4c_01b_odBoxOk 3
      ⟨3271, 3399, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_231 :
    b6r4c_01b_odBoxOk 3
      ⟨3399, 3527, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_232 :
    b6r4c_01b_odBoxOk 3
      ⟨3527, 3655, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_233 :
    b6r4c_01b_odBoxOk 3
      ⟨3655, 3783, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_234 :
    b6r4c_01b_odBoxOk 3
      ⟨3783, 3911, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_235 :
    b6r4c_01b_odBoxOk 3
      ⟨3911, 4039, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_236 :
    b6r4c_01b_odBoxOk 3
      ⟨4039, 4167, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_237 :
    b6r4c_01b_odBoxOk 3
      ⟨4167, 4295, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_238 :
    b6r4c_01b_odBoxOk 3
      ⟨4295, 4423, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_239 :
    b6r4c_01b_odBoxOk 3
      ⟨4423, 4551, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_240 :
    b6r4c_01b_odBoxOk 3
      ⟨4551, 4679, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_241 :
    b6r4c_01b_odBoxOk 3
      ⟨4679, 4807, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_242 :
    b6r4c_01b_odBoxOk 3
      ⟨4807, 4935, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_243 :
    b6r4c_01b_odBoxOk 3
      ⟨4935, 5063, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_244 :
    b6r4c_01b_odBoxOk 3
      ⟨5063, 5191, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_245 :
    b6r4c_01b_odBoxOk 3
      ⟨5191, 5319, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_246 :
    b6r4c_01b_odBoxOk 3
      ⟨5319, 5447, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_247 :
    b6r4c_01b_odBoxOk 3
      ⟨5447, 5703, 128, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_248 :
    b6r4c_01b_odBoxOk 3
      ⟨11406, 11847, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_249 :
    b6r4c_01b_odBoxOk 3
      ⟨11847, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 3
      48 1
      649 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 3
      48 1
      4 1 (b6r4c_01b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_59 <|
  hr
private theorem b6r4c_01b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 3
      48 1
      1045 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 3
      48 1
      649 128 (b6r4c_01b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_119 <|
  hr
private theorem b6r4c_01b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 3
      48 1
      1287 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 3
      48 1
      1045 128 (b6r4c_01b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_179 <|
  hr
private theorem b6r4c_01b_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 3
      48 1
      4551 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 3
      48 1
      1287 128 (b6r4c_01b_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_239 <|
  hr
private theorem b6r4c_01b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 3
      48 1
      4551 128 b6r4c_01b_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od3_249 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4c_01b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 3
      48 1
      4 1 b6r4c_01b_od3_boxes = true :=
  b6r4c_01b_od3_ok_s0 <|
  b6r4c_01b_od3_ok_s1 <|
  b6r4c_01b_od3_ok_s2 <|
  b6r4c_01b_od3_ok_s3 <|
  b6r4c_01b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
