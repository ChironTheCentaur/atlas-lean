/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C00bCore

/-!
# Mixed Odd Chunk 3 for `[0.517175,0.51735]x[1.3986,1.3988]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r4c_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_00b_od3_0 :
    b6r4c_00b_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_1 :
    b6r4c_00b_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_2 :
    b6r4c_00b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_3 :
    b6r4c_00b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_4 :
    b6r4c_00b_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_5 :
    b6r4c_00b_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_6 :
    b6r4c_00b_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_7 :
    b6r4c_00b_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_8 :
    b6r4c_00b_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_9 :
    b6r4c_00b_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_10 :
    b6r4c_00b_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_11 :
    b6r4c_00b_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_12 :
    b6r4c_00b_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_13 :
    b6r4c_00b_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_14 :
    b6r4c_00b_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_15 :
    b6r4c_00b_odBoxOk 3
      ⟨143, 144, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_16 :
    b6r4c_00b_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_17 :
    b6r4c_00b_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_18 :
    b6r4c_00b_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_19 :
    b6r4c_00b_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_20 :
    b6r4c_00b_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_21 :
    b6r4c_00b_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_22 :
    b6r4c_00b_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_23 :
    b6r4c_00b_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_24 :
    b6r4c_00b_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_25 :
    b6r4c_00b_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_26 :
    b6r4c_00b_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_27 :
    b6r4c_00b_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_28 :
    b6r4c_00b_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_29 :
    b6r4c_00b_odBoxOk 3
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_30 :
    b6r4c_00b_odBoxOk 3
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_31 :
    b6r4c_00b_odBoxOk 3
      ⟨592, 593, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_32 :
    b6r4c_00b_odBoxOk 3
      ⟨593, 594, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_33 :
    b6r4c_00b_odBoxOk 3
      ⟨594, 595, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_34 :
    b6r4c_00b_odBoxOk 3
      ⟨595, 596, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_35 :
    b6r4c_00b_odBoxOk 3
      ⟨596, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_36 :
    b6r4c_00b_odBoxOk 3
      ⟨597, 598, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_37 :
    b6r4c_00b_odBoxOk 3
      ⟨598, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_38 :
    b6r4c_00b_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_39 :
    b6r4c_00b_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_40 :
    b6r4c_00b_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_41 :
    b6r4c_00b_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_42 :
    b6r4c_00b_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_43 :
    b6r4c_00b_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_44 :
    b6r4c_00b_odBoxOk 3
      ⟨605, 607, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_45 :
    b6r4c_00b_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_46 :
    b6r4c_00b_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_47 :
    b6r4c_00b_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_48 :
    b6r4c_00b_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_49 :
    b6r4c_00b_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_50 :
    b6r4c_00b_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_51 :
    b6r4c_00b_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_52 :
    b6r4c_00b_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_53 :
    b6r4c_00b_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_54 :
    b6r4c_00b_odBoxOk 3
      ⟨625, 629, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_55 :
    b6r4c_00b_odBoxOk 3
      ⟨629, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_56 :
    b6r4c_00b_odBoxOk 3
      ⟨633, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_57 :
    b6r4c_00b_odBoxOk 3
      ⟨637, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_58 :
    b6r4c_00b_odBoxOk 3
      ⟨641, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_59 :
    b6r4c_00b_odBoxOk 3
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_60 :
    b6r4c_00b_odBoxOk 3
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_61 :
    b6r4c_00b_odBoxOk 3
      ⟨653, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_62 :
    b6r4c_00b_odBoxOk 3
      ⟨657, 661, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_63 :
    b6r4c_00b_odBoxOk 3
      ⟨661, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_64 :
    b6r4c_00b_odBoxOk 3
      ⟨665, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_65 :
    b6r4c_00b_odBoxOk 3
      ⟨669, 673, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_66 :
    b6r4c_00b_odBoxOk 3
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_67 :
    b6r4c_00b_odBoxOk 3
      ⟨677, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_68 :
    b6r4c_00b_odBoxOk 3
      ⟨685, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_69 :
    b6r4c_00b_odBoxOk 3
      ⟨693, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_70 :
    b6r4c_00b_odBoxOk 3
      ⟨701, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_71 :
    b6r4c_00b_odBoxOk 3
      ⟨709, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_72 :
    b6r4c_00b_odBoxOk 3
      ⟨717, 725, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_73 :
    b6r4c_00b_odBoxOk 3
      ⟨725, 733, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_74 :
    b6r4c_00b_odBoxOk 3
      ⟨733, 741, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_75 :
    b6r4c_00b_odBoxOk 3
      ⟨741, 749, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_76 :
    b6r4c_00b_odBoxOk 3
      ⟨749, 757, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_77 :
    b6r4c_00b_odBoxOk 3
      ⟨757, 765, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_78 :
    b6r4c_00b_odBoxOk 3
      ⟨765, 773, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_79 :
    b6r4c_00b_odBoxOk 3
      ⟨773, 781, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_80 :
    b6r4c_00b_odBoxOk 3
      ⟨781, 789, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_81 :
    b6r4c_00b_odBoxOk 3
      ⟨789, 797, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_82 :
    b6r4c_00b_odBoxOk 3
      ⟨797, 805, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_83 :
    b6r4c_00b_odBoxOk 3
      ⟨805, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_84 :
    b6r4c_00b_odBoxOk 3
      ⟨813, 821, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_85 :
    b6r4c_00b_odBoxOk 3
      ⟨821, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_86 :
    b6r4c_00b_odBoxOk 3
      ⟨829, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_87 :
    b6r4c_00b_odBoxOk 3
      ⟨837, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_88 :
    b6r4c_00b_odBoxOk 3
      ⟨845, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_89 :
    b6r4c_00b_odBoxOk 3
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_90 :
    b6r4c_00b_odBoxOk 3
      ⟨861, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_91 :
    b6r4c_00b_odBoxOk 3
      ⟨869, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_92 :
    b6r4c_00b_odBoxOk 3
      ⟨877, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_93 :
    b6r4c_00b_odBoxOk 3
      ⟨885, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_94 :
    b6r4c_00b_odBoxOk 3
      ⟨893, 901, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_95 :
    b6r4c_00b_odBoxOk 3
      ⟨901, 909, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_96 :
    b6r4c_00b_odBoxOk 3
      ⟨909, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_97 :
    b6r4c_00b_odBoxOk 3
      ⟨917, 925, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_98 :
    b6r4c_00b_odBoxOk 3
      ⟨925, 933, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_99 :
    b6r4c_00b_odBoxOk 3
      ⟨933, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_100 :
    b6r4c_00b_odBoxOk 3
      ⟨941, 949, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_101 :
    b6r4c_00b_odBoxOk 3
      ⟨949, 957, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_102 :
    b6r4c_00b_odBoxOk 3
      ⟨957, 965, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_103 :
    b6r4c_00b_odBoxOk 3
      ⟨965, 973, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_104 :
    b6r4c_00b_odBoxOk 3
      ⟨973, 981, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_105 :
    b6r4c_00b_odBoxOk 3
      ⟨981, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_106 :
    b6r4c_00b_odBoxOk 3
      ⟨989, 993, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_107 :
    b6r4c_00b_odBoxOk 3
      ⟨993, 997, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_108 :
    b6r4c_00b_odBoxOk 3
      ⟨997, 1001, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_109 :
    b6r4c_00b_odBoxOk 3
      ⟨1001, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_110 :
    b6r4c_00b_odBoxOk 3
      ⟨1005, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_111 :
    b6r4c_00b_odBoxOk 3
      ⟨1009, 1013, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_112 :
    b6r4c_00b_odBoxOk 3
      ⟨1013, 1017, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_113 :
    b6r4c_00b_odBoxOk 3
      ⟨1017, 1021, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_114 :
    b6r4c_00b_odBoxOk 3
      ⟨1021, 1025, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_115 :
    b6r4c_00b_odBoxOk 3
      ⟨1025, 1029, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_116 :
    b6r4c_00b_odBoxOk 3
      ⟨1029, 1033, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_117 :
    b6r4c_00b_odBoxOk 3
      ⟨1033, 1037, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_118 :
    b6r4c_00b_odBoxOk 3
      ⟨1037, 1041, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_119 :
    b6r4c_00b_odBoxOk 3
      ⟨1041, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_120 :
    b6r4c_00b_odBoxOk 3
      ⟨1045, 1049, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_121 :
    b6r4c_00b_odBoxOk 3
      ⟨1049, 1053, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_122 :
    b6r4c_00b_odBoxOk 3
      ⟨1053, 1057, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_123 :
    b6r4c_00b_odBoxOk 3
      ⟨1057, 1061, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_124 :
    b6r4c_00b_odBoxOk 3
      ⟨1061, 1063, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_125 :
    b6r4c_00b_odBoxOk 3
      ⟨1063, 1065, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_126 :
    b6r4c_00b_odBoxOk 3
      ⟨1065, 1067, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_127 :
    b6r4c_00b_odBoxOk 3
      ⟨1067, 1069, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_128 :
    b6r4c_00b_odBoxOk 3
      ⟨1069, 1071, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_129 :
    b6r4c_00b_odBoxOk 3
      ⟨1071, 1073, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_130 :
    b6r4c_00b_odBoxOk 3
      ⟨1073, 1075, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_131 :
    b6r4c_00b_odBoxOk 3
      ⟨1075, 1077, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_132 :
    b6r4c_00b_odBoxOk 3
      ⟨1077, 1079, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_133 :
    b6r4c_00b_odBoxOk 3
      ⟨1079, 1081, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_134 :
    b6r4c_00b_odBoxOk 3
      ⟨1081, 1083, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_135 :
    b6r4c_00b_odBoxOk 3
      ⟨1083, 1085, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_136 :
    b6r4c_00b_odBoxOk 3
      ⟨1085, 1087, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_137 :
    b6r4c_00b_odBoxOk 3
      ⟨1087, 1089, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_138 :
    b6r4c_00b_odBoxOk 3
      ⟨1089, 1091, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_139 :
    b6r4c_00b_odBoxOk 3
      ⟨1091, 1093, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_140 :
    b6r4c_00b_odBoxOk 3
      ⟨1093, 1095, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_141 :
    b6r4c_00b_odBoxOk 3
      ⟨1095, 1097, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_142 :
    b6r4c_00b_odBoxOk 3
      ⟨1097, 1099, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_143 :
    b6r4c_00b_odBoxOk 3
      ⟨1099, 1101, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_144 :
    b6r4c_00b_odBoxOk 3
      ⟨1101, 1103, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_145 :
    b6r4c_00b_odBoxOk 3
      ⟨1103, 1105, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_146 :
    b6r4c_00b_odBoxOk 3
      ⟨1105, 1107, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_147 :
    b6r4c_00b_odBoxOk 3
      ⟨1107, 1109, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_148 :
    b6r4c_00b_odBoxOk 3
      ⟨1109, 1111, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_149 :
    b6r4c_00b_odBoxOk 3
      ⟨1111, 1113, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_150 :
    b6r4c_00b_odBoxOk 3
      ⟨1113, 1115, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_151 :
    b6r4c_00b_odBoxOk 3
      ⟨1115, 1117, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_152 :
    b6r4c_00b_odBoxOk 3
      ⟨1117, 1121, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_153 :
    b6r4c_00b_odBoxOk 3
      ⟨1121, 1125, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_154 :
    b6r4c_00b_odBoxOk 3
      ⟨1125, 1129, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_155 :
    b6r4c_00b_odBoxOk 3
      ⟨1129, 1133, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_156 :
    b6r4c_00b_odBoxOk 3
      ⟨1133, 1137, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_157 :
    b6r4c_00b_odBoxOk 3
      ⟨1137, 1141, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_158 :
    b6r4c_00b_odBoxOk 3
      ⟨1141, 1145, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_159 :
    b6r4c_00b_odBoxOk 3
      ⟨1145, 1149, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_160 :
    b6r4c_00b_odBoxOk 3
      ⟨1149, 1153, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_161 :
    b6r4c_00b_odBoxOk 3
      ⟨1153, 1157, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_162 :
    b6r4c_00b_odBoxOk 3
      ⟨1157, 1161, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_163 :
    b6r4c_00b_odBoxOk 3
      ⟨1161, 1165, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_164 :
    b6r4c_00b_odBoxOk 3
      ⟨1165, 1169, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_165 :
    b6r4c_00b_odBoxOk 3
      ⟨1169, 1177, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_166 :
    b6r4c_00b_odBoxOk 3
      ⟨1177, 1185, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_167 :
    b6r4c_00b_odBoxOk 3
      ⟨1185, 1193, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_168 :
    b6r4c_00b_odBoxOk 3
      ⟨1193, 1201, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_169 :
    b6r4c_00b_odBoxOk 3
      ⟨1201, 1209, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_170 :
    b6r4c_00b_odBoxOk 3
      ⟨1209, 1217, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_171 :
    b6r4c_00b_odBoxOk 3
      ⟨1217, 1225, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_172 :
    b6r4c_00b_odBoxOk 3
      ⟨1225, 1233, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_173 :
    b6r4c_00b_odBoxOk 3
      ⟨1233, 1241, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_174 :
    b6r4c_00b_odBoxOk 3
      ⟨1241, 1249, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_175 :
    b6r4c_00b_odBoxOk 3
      ⟨1249, 1257, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_176 :
    b6r4c_00b_odBoxOk 3
      ⟨1257, 1265, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_177 :
    b6r4c_00b_odBoxOk 3
      ⟨1265, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_178 :
    b6r4c_00b_odBoxOk 3
      ⟨1273, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_179 :
    b6r4c_00b_odBoxOk 3
      ⟨1281, 1297, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_180 :
    b6r4c_00b_odBoxOk 3
      ⟨1297, 1313, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_181 :
    b6r4c_00b_odBoxOk 3
      ⟨1313, 1329, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_182 :
    b6r4c_00b_odBoxOk 3
      ⟨1329, 1345, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_183 :
    b6r4c_00b_odBoxOk 3
      ⟨1345, 1361, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_184 :
    b6r4c_00b_odBoxOk 3
      ⟨1361, 1377, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_185 :
    b6r4c_00b_odBoxOk 3
      ⟨1377, 1393, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_186 :
    b6r4c_00b_odBoxOk 3
      ⟨1393, 1409, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_187 :
    b6r4c_00b_odBoxOk 3
      ⟨1409, 1425, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_188 :
    b6r4c_00b_odBoxOk 3
      ⟨1425, 1441, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_189 :
    b6r4c_00b_odBoxOk 3
      ⟨1441, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_190 :
    b6r4c_00b_odBoxOk 3
      ⟨1457, 1473, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_191 :
    b6r4c_00b_odBoxOk 3
      ⟨1473, 1489, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_192 :
    b6r4c_00b_odBoxOk 3
      ⟨1489, 1505, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_193 :
    b6r4c_00b_odBoxOk 3
      ⟨1505, 1521, 128, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_194 :
    b6r4c_00b_odBoxOk 3
      ⟨1521, 1537, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_195 :
    b6r4c_00b_odBoxOk 3
      ⟨1537, 1569, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_196 :
    b6r4c_00b_odBoxOk 3
      ⟨1569, 1601, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_197 :
    b6r4c_00b_odBoxOk 3
      ⟨1601, 1633, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_198 :
    b6r4c_00b_odBoxOk 3
      ⟨1633, 1665, 128, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_199 :
    b6r4c_00b_odBoxOk 3
      ⟨1665, 1697, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_200 :
    b6r4c_00b_odBoxOk 3
      ⟨1697, 1729, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_201 :
    b6r4c_00b_odBoxOk 3
      ⟨1729, 1761, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_202 :
    b6r4c_00b_odBoxOk 3
      ⟨1761, 1793, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_203 :
    b6r4c_00b_odBoxOk 3
      ⟨1793, 1825, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_204 :
    b6r4c_00b_odBoxOk 3
      ⟨1825, 1857, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_205 :
    b6r4c_00b_odBoxOk 3
      ⟨1857, 1889, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_206 :
    b6r4c_00b_odBoxOk 3
      ⟨1889, 1921, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_207 :
    b6r4c_00b_odBoxOk 3
      ⟨1921, 1953, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_208 :
    b6r4c_00b_odBoxOk 3
      ⟨1953, 1985, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_209 :
    b6r4c_00b_odBoxOk 3
      ⟨1985, 2017, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_210 :
    b6r4c_00b_odBoxOk 3
      ⟨2017, 2049, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_211 :
    b6r4c_00b_odBoxOk 3
      ⟨2049, 2113, 128, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_212 :
    b6r4c_00b_odBoxOk 3
      ⟨2113, 2177, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_213 :
    b6r4c_00b_odBoxOk 3
      ⟨2177, 2241, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_214 :
    b6r4c_00b_odBoxOk 3
      ⟨2241, 2305, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_215 :
    b6r4c_00b_odBoxOk 3
      ⟨2305, 2369, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_216 :
    b6r4c_00b_odBoxOk 3
      ⟨2369, 2433, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_217 :
    b6r4c_00b_odBoxOk 3
      ⟨2433, 2497, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_218 :
    b6r4c_00b_odBoxOk 3
      ⟨2497, 2561, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_219 :
    b6r4c_00b_odBoxOk 3
      ⟨2561, 2625, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_220 :
    b6r4c_00b_odBoxOk 3
      ⟨2625, 2689, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_221 :
    b6r4c_00b_odBoxOk 3
      ⟨2689, 2753, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_222 :
    b6r4c_00b_odBoxOk 3
      ⟨2753, 2817, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_223 :
    b6r4c_00b_odBoxOk 3
      ⟨2817, 2881, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_224 :
    b6r4c_00b_odBoxOk 3
      ⟨2881, 2945, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_225 :
    b6r4c_00b_odBoxOk 3
      ⟨2945, 3009, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_226 :
    b6r4c_00b_odBoxOk 3
      ⟨3009, 3073, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_227 :
    b6r4c_00b_odBoxOk 3
      ⟨3073, 3137, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_228 :
    b6r4c_00b_odBoxOk 3
      ⟨3137, 3265, 128, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_229 :
    b6r4c_00b_odBoxOk 3
      ⟨3265, 3393, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_230 :
    b6r4c_00b_odBoxOk 3
      ⟨3393, 3521, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_231 :
    b6r4c_00b_odBoxOk 3
      ⟨3521, 3649, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_232 :
    b6r4c_00b_odBoxOk 3
      ⟨3649, 3777, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_233 :
    b6r4c_00b_odBoxOk 3
      ⟨3777, 3905, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_234 :
    b6r4c_00b_odBoxOk 3
      ⟨3905, 4033, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_235 :
    b6r4c_00b_odBoxOk 3
      ⟨4033, 4161, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_236 :
    b6r4c_00b_odBoxOk 3
      ⟨4161, 4289, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_237 :
    b6r4c_00b_odBoxOk 3
      ⟨4289, 4417, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_238 :
    b6r4c_00b_odBoxOk 3
      ⟨4417, 4545, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_239 :
    b6r4c_00b_odBoxOk 3
      ⟨4545, 4673, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_240 :
    b6r4c_00b_odBoxOk 3
      ⟨4673, 4801, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_241 :
    b6r4c_00b_odBoxOk 3
      ⟨4801, 4929, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_242 :
    b6r4c_00b_odBoxOk 3
      ⟨4929, 5057, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_243 :
    b6r4c_00b_odBoxOk 3
      ⟨5057, 5185, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_244 :
    b6r4c_00b_odBoxOk 3
      ⟨5185, 5313, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_245 :
    b6r4c_00b_odBoxOk 3
      ⟨5313, 5441, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_246 :
    b6r4c_00b_odBoxOk 3
      ⟨5441, 5697, 128, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_247 :
    b6r4c_00b_odBoxOk 3
      ⟨11394, 11841, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_248 :
    b6r4c_00b_odBoxOk 3
      ⟨11841, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 3
      48 1
      649 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 3
      48 1
      4 1 (b6r4c_00b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_59 <|
  hr
private theorem b6r4c_00b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 3
      48 1
      1045 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 3
      48 1
      649 128 (b6r4c_00b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_119 <|
  hr
private theorem b6r4c_00b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 3
      48 1
      1297 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 3
      48 1
      1045 128 (b6r4c_00b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_179 <|
  hr
private theorem b6r4c_00b_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 3
      48 1
      4673 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 3
      48 1
      1297 128 (b6r4c_00b_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_239 <|
  hr
private theorem b6r4c_00b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 3
      48 1
      4673 128 b6r4c_00b_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od3_248 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4c_00b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 3
      48 1
      4 1 b6r4c_00b_od3_boxes = true :=
  b6r4c_00b_od3_ok_s0 <|
  b6r4c_00b_od3_ok_s1 <|
  b6r4c_00b_od3_ok_s2 <|
  b6r4c_00b_od3_ok_s3 <|
  b6r4c_00b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
