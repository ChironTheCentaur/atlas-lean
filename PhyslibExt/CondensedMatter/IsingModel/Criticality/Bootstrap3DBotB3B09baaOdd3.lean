/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09baaCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5177]x[1.317,1.3185]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b3b_09baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09baa_od3_0 :
    b3b_09baa_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_1 :
    b3b_09baa_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_2 :
    b3b_09baa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_3 :
    b3b_09baa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_4 :
    b3b_09baa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_5 :
    b3b_09baa_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_6 :
    b3b_09baa_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_7 :
    b3b_09baa_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_8 :
    b3b_09baa_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_9 :
    b3b_09baa_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_10 :
    b3b_09baa_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_11 :
    b3b_09baa_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_12 :
    b3b_09baa_odBoxOk 3
      ⟨140, 141, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_13 :
    b3b_09baa_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_14 :
    b3b_09baa_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_15 :
    b3b_09baa_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_16 :
    b3b_09baa_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_17 :
    b3b_09baa_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_18 :
    b3b_09baa_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_19 :
    b3b_09baa_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_20 :
    b3b_09baa_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_21 :
    b3b_09baa_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_22 :
    b3b_09baa_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_23 :
    b3b_09baa_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_24 :
    b3b_09baa_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_25 :
    b3b_09baa_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_26 :
    b3b_09baa_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_27 :
    b3b_09baa_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_28 :
    b3b_09baa_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_29 :
    b3b_09baa_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_30 :
    b3b_09baa_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_31 :
    b3b_09baa_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_32 :
    b3b_09baa_odBoxOk 3
      ⟨589, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_33 :
    b3b_09baa_odBoxOk 3
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_34 :
    b3b_09baa_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_35 :
    b3b_09baa_odBoxOk 3
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_36 :
    b3b_09baa_odBoxOk 3
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_37 :
    b3b_09baa_odBoxOk 3
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_38 :
    b3b_09baa_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_39 :
    b3b_09baa_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_40 :
    b3b_09baa_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_41 :
    b3b_09baa_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_42 :
    b3b_09baa_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_43 :
    b3b_09baa_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_44 :
    b3b_09baa_odBoxOk 3
      ⟨613, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_45 :
    b3b_09baa_odBoxOk 3
      ⟨617, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_46 :
    b3b_09baa_odBoxOk 3
      ⟨621, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_47 :
    b3b_09baa_odBoxOk 3
      ⟨625, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_48 :
    b3b_09baa_odBoxOk 3
      ⟨629, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_49 :
    b3b_09baa_odBoxOk 3
      ⟨633, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_50 :
    b3b_09baa_odBoxOk 3
      ⟨637, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_51 :
    b3b_09baa_odBoxOk 3
      ⟨641, 645, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_52 :
    b3b_09baa_odBoxOk 3
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_53 :
    b3b_09baa_odBoxOk 3
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_54 :
    b3b_09baa_odBoxOk 3
      ⟨653, 657, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_55 :
    b3b_09baa_odBoxOk 3
      ⟨657, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_56 :
    b3b_09baa_odBoxOk 3
      ⟨661, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_57 :
    b3b_09baa_odBoxOk 3
      ⟨665, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_58 :
    b3b_09baa_odBoxOk 3
      ⟨669, 673, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_59 :
    b3b_09baa_odBoxOk 3
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_60 :
    b3b_09baa_odBoxOk 3
      ⟨677, 685, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_61 :
    b3b_09baa_odBoxOk 3
      ⟨685, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_62 :
    b3b_09baa_odBoxOk 3
      ⟨693, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_63 :
    b3b_09baa_odBoxOk 3
      ⟨701, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_64 :
    b3b_09baa_odBoxOk 3
      ⟨709, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_65 :
    b3b_09baa_odBoxOk 3
      ⟨717, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_66 :
    b3b_09baa_odBoxOk 3
      ⟨725, 733, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_67 :
    b3b_09baa_odBoxOk 3
      ⟨733, 741, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_68 :
    b3b_09baa_odBoxOk 3
      ⟨741, 749, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_69 :
    b3b_09baa_odBoxOk 3
      ⟨749, 757, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_70 :
    b3b_09baa_odBoxOk 3
      ⟨757, 765, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_71 :
    b3b_09baa_odBoxOk 3
      ⟨765, 773, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_72 :
    b3b_09baa_odBoxOk 3
      ⟨773, 781, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_73 :
    b3b_09baa_odBoxOk 3
      ⟨781, 789, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_74 :
    b3b_09baa_odBoxOk 3
      ⟨789, 797, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_75 :
    b3b_09baa_odBoxOk 3
      ⟨797, 805, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_76 :
    b3b_09baa_odBoxOk 3
      ⟨805, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_77 :
    b3b_09baa_odBoxOk 3
      ⟨813, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_78 :
    b3b_09baa_odBoxOk 3
      ⟨821, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_79 :
    b3b_09baa_odBoxOk 3
      ⟨829, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_80 :
    b3b_09baa_odBoxOk 3
      ⟨837, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_81 :
    b3b_09baa_odBoxOk 3
      ⟨845, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_82 :
    b3b_09baa_odBoxOk 3
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_83 :
    b3b_09baa_odBoxOk 3
      ⟨861, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_84 :
    b3b_09baa_odBoxOk 3
      ⟨869, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_85 :
    b3b_09baa_odBoxOk 3
      ⟨877, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_86 :
    b3b_09baa_odBoxOk 3
      ⟨885, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_87 :
    b3b_09baa_odBoxOk 3
      ⟨893, 901, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_88 :
    b3b_09baa_odBoxOk 3
      ⟨901, 909, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_89 :
    b3b_09baa_odBoxOk 3
      ⟨909, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_90 :
    b3b_09baa_odBoxOk 3
      ⟨917, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_91 :
    b3b_09baa_odBoxOk 3
      ⟨925, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_92 :
    b3b_09baa_odBoxOk 3
      ⟨933, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_93 :
    b3b_09baa_odBoxOk 3
      ⟨941, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_94 :
    b3b_09baa_odBoxOk 3
      ⟨949, 957, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_95 :
    b3b_09baa_odBoxOk 3
      ⟨957, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_96 :
    b3b_09baa_odBoxOk 3
      ⟨965, 973, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_97 :
    b3b_09baa_odBoxOk 3
      ⟨973, 981, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_98 :
    b3b_09baa_odBoxOk 3
      ⟨981, 989, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_99 :
    b3b_09baa_odBoxOk 3
      ⟨989, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_100 :
    b3b_09baa_odBoxOk 3
      ⟨997, 1005, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_101 :
    b3b_09baa_odBoxOk 3
      ⟨1005, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_102 :
    b3b_09baa_odBoxOk 3
      ⟨1013, 1021, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_103 :
    b3b_09baa_odBoxOk 3
      ⟨1021, 1029, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_104 :
    b3b_09baa_odBoxOk 3
      ⟨1029, 1037, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_105 :
    b3b_09baa_odBoxOk 3
      ⟨1037, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_106 :
    b3b_09baa_odBoxOk 3
      ⟨1045, 1061, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_107 :
    b3b_09baa_odBoxOk 3
      ⟨1061, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_108 :
    b3b_09baa_odBoxOk 3
      ⟨1077, 1093, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_109 :
    b3b_09baa_odBoxOk 3
      ⟨1093, 1109, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_110 :
    b3b_09baa_odBoxOk 3
      ⟨1109, 1125, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_111 :
    b3b_09baa_odBoxOk 3
      ⟨1125, 1141, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_112 :
    b3b_09baa_odBoxOk 3
      ⟨1141, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_113 :
    b3b_09baa_odBoxOk 3
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_114 :
    b3b_09baa_odBoxOk 3
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_115 :
    b3b_09baa_odBoxOk 3
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_116 :
    b3b_09baa_odBoxOk 3
      ⟨1205, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_117 :
    b3b_09baa_odBoxOk 3
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_118 :
    b3b_09baa_odBoxOk 3
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_119 :
    b3b_09baa_odBoxOk 3
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_120 :
    b3b_09baa_odBoxOk 3
      ⟨1269, 1285, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_121 :
    b3b_09baa_odBoxOk 3
      ⟨1285, 1301, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_122 :
    b3b_09baa_odBoxOk 3
      ⟨1301, 1317, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_123 :
    b3b_09baa_odBoxOk 3
      ⟨1317, 1333, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_124 :
    b3b_09baa_odBoxOk 3
      ⟨1333, 1365, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_125 :
    b3b_09baa_odBoxOk 3
      ⟨1365, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_126 :
    b3b_09baa_odBoxOk 3
      ⟨1397, 1429, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_127 :
    b3b_09baa_odBoxOk 3
      ⟨1429, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_128 :
    b3b_09baa_odBoxOk 3
      ⟨1461, 1493, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_129 :
    b3b_09baa_odBoxOk 3
      ⟨1493, 1525, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_130 :
    b3b_09baa_odBoxOk 3
      ⟨1525, 1557, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_131 :
    b3b_09baa_odBoxOk 3
      ⟨1557, 1589, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_132 :
    b3b_09baa_odBoxOk 3
      ⟨1589, 1621, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_133 :
    b3b_09baa_odBoxOk 3
      ⟨1621, 1653, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_134 :
    b3b_09baa_odBoxOk 3
      ⟨1653, 1685, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_135 :
    b3b_09baa_odBoxOk 3
      ⟨1685, 1717, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_136 :
    b3b_09baa_odBoxOk 3
      ⟨1717, 1749, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_137 :
    b3b_09baa_odBoxOk 3
      ⟨1749, 1781, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_138 :
    b3b_09baa_odBoxOk 3
      ⟨1781, 1845, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_139 :
    b3b_09baa_odBoxOk 3
      ⟨1845, 1909, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_140 :
    b3b_09baa_odBoxOk 3
      ⟨1909, 1973, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_141 :
    b3b_09baa_odBoxOk 3
      ⟨1973, 2037, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_142 :
    b3b_09baa_odBoxOk 3
      ⟨2037, 2101, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_143 :
    b3b_09baa_odBoxOk 3
      ⟨2101, 2165, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_144 :
    b3b_09baa_odBoxOk 3
      ⟨2165, 2229, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_145 :
    b3b_09baa_odBoxOk 3
      ⟨2229, 2293, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_146 :
    b3b_09baa_odBoxOk 3
      ⟨2293, 2357, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_147 :
    b3b_09baa_odBoxOk 3
      ⟨2357, 2421, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_148 :
    b3b_09baa_odBoxOk 3
      ⟨2421, 2485, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_149 :
    b3b_09baa_odBoxOk 3
      ⟨2485, 2549, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_150 :
    b3b_09baa_odBoxOk 3
      ⟨2549, 2613, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_151 :
    b3b_09baa_odBoxOk 3
      ⟨2613, 2677, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_152 :
    b3b_09baa_odBoxOk 3
      ⟨2677, 2805, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_153 :
    b3b_09baa_odBoxOk 3
      ⟨2805, 2933, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_154 :
    b3b_09baa_odBoxOk 3
      ⟨2933, 3061, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_155 :
    b3b_09baa_odBoxOk 3
      ⟨3061, 3189, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_156 :
    b3b_09baa_odBoxOk 3
      ⟨3189, 3317, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_157 :
    b3b_09baa_odBoxOk 3
      ⟨3317, 3445, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_158 :
    b3b_09baa_odBoxOk 3
      ⟨3445, 3573, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_159 :
    b3b_09baa_odBoxOk 3
      ⟨3573, 3701, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_160 :
    b3b_09baa_odBoxOk 3
      ⟨3701, 3829, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_161 :
    b3b_09baa_odBoxOk 3
      ⟨3829, 3957, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_162 :
    b3b_09baa_odBoxOk 3
      ⟨3957, 4085, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_163 :
    b3b_09baa_odBoxOk 3
      ⟨4085, 4213, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_164 :
    b3b_09baa_odBoxOk 3
      ⟨4213, 4341, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_165 :
    b3b_09baa_odBoxOk 3
      ⟨4341, 4597, 128, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_166 :
    b3b_09baa_odBoxOk 3
      ⟨4597, 4853, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_167 :
    b3b_09baa_odBoxOk 3
      ⟨4853, 5109, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_168 :
    b3b_09baa_odBoxOk 3
      ⟨5109, 5365, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_169 :
    b3b_09baa_odBoxOk 3
      ⟨5365, 5621, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_170 :
    b3b_09baa_odBoxOk 3
      ⟨5621, 5877, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_171 :
    b3b_09baa_odBoxOk 3
      ⟨5877, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09baa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09baa_pPos b3b_09baa_pNeg b3b_09baa_pPosCol b3b_09baa_pNegCol
      5170 5177 13170 13185 10000 3
      48 1
      677 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09baa_pPos b3b_09baa_pNeg b3b_09baa_pPosCol b3b_09baa_pNegCol
      5170 5177 13170 13185 10000 3
      48 1
      4 1 (b3b_09baa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_59 <|
  hr
private theorem b3b_09baa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09baa_pPos b3b_09baa_pNeg b3b_09baa_pPosCol b3b_09baa_pNegCol
      5170 5177 13170 13185 10000 3
      48 1
      1269 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09baa_pPos b3b_09baa_pNeg b3b_09baa_pPosCol b3b_09baa_pNegCol
      5170 5177 13170 13185 10000 3
      48 1
      677 128 (b3b_09baa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_119 <|
  hr
private theorem b3b_09baa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09baa_pPos b3b_09baa_pNeg b3b_09baa_pPosCol b3b_09baa_pNegCol
      5170 5177 13170 13185 10000 3
      48 1
      1269 128 b3b_09baa_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09baa_od3_171 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09baa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09baa_pPos b3b_09baa_pNeg b3b_09baa_pPosCol b3b_09baa_pNegCol
      5170 5177 13170 13185 10000 3
      48 1
      4 1 b3b_09baa_od3_boxes = true :=
  b3b_09baa_od3_ok_s0 <|
  b3b_09baa_od3_ok_s1 <|
  b3b_09baa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
