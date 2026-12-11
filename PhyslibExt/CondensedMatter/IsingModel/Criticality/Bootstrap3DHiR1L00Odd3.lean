/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_od3_0 :
    hr1l_00_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_1 :
    hr1l_00_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_2 :
    hr1l_00_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_3 :
    hr1l_00_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_4 :
    hr1l_00_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_5 :
    hr1l_00_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_6 :
    hr1l_00_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_7 :
    hr1l_00_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_8 :
    hr1l_00_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_9 :
    hr1l_00_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_10 :
    hr1l_00_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_11 :
    hr1l_00_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_12 :
    hr1l_00_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_13 :
    hr1l_00_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_14 :
    hr1l_00_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_15 :
    hr1l_00_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_16 :
    hr1l_00_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_17 :
    hr1l_00_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_18 :
    hr1l_00_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_19 :
    hr1l_00_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_20 :
    hr1l_00_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_21 :
    hr1l_00_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_22 :
    hr1l_00_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_23 :
    hr1l_00_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_24 :
    hr1l_00_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_25 :
    hr1l_00_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_26 :
    hr1l_00_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_27 :
    hr1l_00_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_28 :
    hr1l_00_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_29 :
    hr1l_00_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_30 :
    hr1l_00_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_31 :
    hr1l_00_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_32 :
    hr1l_00_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_33 :
    hr1l_00_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_34 :
    hr1l_00_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_35 :
    hr1l_00_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_36 :
    hr1l_00_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_37 :
    hr1l_00_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_38 :
    hr1l_00_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_39 :
    hr1l_00_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_40 :
    hr1l_00_odBoxOk 3
      ⟨595, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_41 :
    hr1l_00_odBoxOk 3
      ⟨597, 599, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_42 :
    hr1l_00_odBoxOk 3
      ⟨599, 601, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_43 :
    hr1l_00_odBoxOk 3
      ⟨601, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_44 :
    hr1l_00_odBoxOk 3
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_45 :
    hr1l_00_odBoxOk 3
      ⟨605, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_46 :
    hr1l_00_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_47 :
    hr1l_00_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_48 :
    hr1l_00_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_49 :
    hr1l_00_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_50 :
    hr1l_00_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_51 :
    hr1l_00_odBoxOk 3
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_52 :
    hr1l_00_odBoxOk 3
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_53 :
    hr1l_00_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_54 :
    hr1l_00_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_55 :
    hr1l_00_odBoxOk 3
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_56 :
    hr1l_00_odBoxOk 3
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_57 :
    hr1l_00_odBoxOk 3
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_58 :
    hr1l_00_odBoxOk 3
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_59 :
    hr1l_00_odBoxOk 3
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_60 :
    hr1l_00_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_61 :
    hr1l_00_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_62 :
    hr1l_00_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_63 :
    hr1l_00_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_64 :
    hr1l_00_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_65 :
    hr1l_00_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_66 :
    hr1l_00_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_67 :
    hr1l_00_odBoxOk 3
      ⟨649, 653, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_68 :
    hr1l_00_odBoxOk 3
      ⟨653, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_69 :
    hr1l_00_odBoxOk 3
      ⟨657, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_70 :
    hr1l_00_odBoxOk 3
      ⟨661, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_71 :
    hr1l_00_odBoxOk 3
      ⟨665, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_72 :
    hr1l_00_odBoxOk 3
      ⟨669, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_73 :
    hr1l_00_odBoxOk 3
      ⟨673, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_74 :
    hr1l_00_odBoxOk 3
      ⟨677, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_75 :
    hr1l_00_odBoxOk 3
      ⟨681, 685, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_76 :
    hr1l_00_odBoxOk 3
      ⟨685, 689, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_77 :
    hr1l_00_odBoxOk 3
      ⟨689, 693, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_78 :
    hr1l_00_odBoxOk 3
      ⟨693, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_79 :
    hr1l_00_odBoxOk 3
      ⟨701, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_80 :
    hr1l_00_odBoxOk 3
      ⟨709, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_81 :
    hr1l_00_odBoxOk 3
      ⟨717, 725, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_82 :
    hr1l_00_odBoxOk 3
      ⟨725, 733, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_83 :
    hr1l_00_odBoxOk 3
      ⟨733, 741, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_84 :
    hr1l_00_odBoxOk 3
      ⟨741, 749, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_85 :
    hr1l_00_odBoxOk 3
      ⟨749, 757, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_86 :
    hr1l_00_odBoxOk 3
      ⟨757, 765, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_87 :
    hr1l_00_odBoxOk 3
      ⟨765, 781, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_88 :
    hr1l_00_odBoxOk 3
      ⟨781, 797, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_89 :
    hr1l_00_odBoxOk 3
      ⟨797, 813, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_90 :
    hr1l_00_odBoxOk 3
      ⟨813, 829, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_91 :
    hr1l_00_odBoxOk 3
      ⟨829, 845, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_92 :
    hr1l_00_odBoxOk 3
      ⟨845, 861, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_93 :
    hr1l_00_odBoxOk 3
      ⟨861, 877, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_94 :
    hr1l_00_odBoxOk 3
      ⟨877, 893, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_95 :
    hr1l_00_odBoxOk 3
      ⟨893, 925, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_96 :
    hr1l_00_odBoxOk 3
      ⟨925, 957, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_97 :
    hr1l_00_odBoxOk 3
      ⟨957, 989, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_98 :
    hr1l_00_odBoxOk 3
      ⟨989, 1021, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_99 :
    hr1l_00_odBoxOk 3
      ⟨1021, 1053, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_100 :
    hr1l_00_odBoxOk 3
      ⟨1053, 1085, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_101 :
    hr1l_00_odBoxOk 3
      ⟨1085, 1117, 128, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_102 :
    hr1l_00_odBoxOk 3
      ⟨1117, 1149, 128, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_103 :
    hr1l_00_odBoxOk 3
      ⟨1149, 1181, 128, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_104 :
    hr1l_00_odBoxOk 3
      ⟨1181, 1213, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_105 :
    hr1l_00_odBoxOk 3
      ⟨1213, 1277, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_106 :
    hr1l_00_odBoxOk 3
      ⟨1277, 1341, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_107 :
    hr1l_00_odBoxOk 3
      ⟨1341, 1405, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_108 :
    hr1l_00_odBoxOk 3
      ⟨1405, 1469, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_109 :
    hr1l_00_odBoxOk 3
      ⟨1469, 1533, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_110 :
    hr1l_00_odBoxOk 3
      ⟨1533, 1597, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_111 :
    hr1l_00_odBoxOk 3
      ⟨1597, 1661, 128, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_112 :
    hr1l_00_odBoxOk 3
      ⟨1661, 1725, 128, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_113 :
    hr1l_00_odBoxOk 3
      ⟨1725, 1789, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_114 :
    hr1l_00_odBoxOk 3
      ⟨1789, 1853, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_115 :
    hr1l_00_odBoxOk 3
      ⟨1853, 1981, 128, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_116 :
    hr1l_00_odBoxOk 3
      ⟨1981, 2109, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_117 :
    hr1l_00_odBoxOk 3
      ⟨2109, 2237, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_118 :
    hr1l_00_odBoxOk 3
      ⟨2237, 2365, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_119 :
    hr1l_00_odBoxOk 3
      ⟨2365, 2493, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_120 :
    hr1l_00_odBoxOk 3
      ⟨2493, 2621, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_121 :
    hr1l_00_odBoxOk 3
      ⟨2621, 2749, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_122 :
    hr1l_00_odBoxOk 3
      ⟨2749, 2877, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_123 :
    hr1l_00_odBoxOk 3
      ⟨2877, 3005, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_124 :
    hr1l_00_odBoxOk 3
      ⟨3005, 3133, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_125 :
    hr1l_00_odBoxOk 3
      ⟨3133, 3389, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_126 :
    hr1l_00_odBoxOk 3
      ⟨3389, 3645, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_127 :
    hr1l_00_odBoxOk 3
      ⟨3645, 3901, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_128 :
    hr1l_00_odBoxOk 3
      ⟨3901, 4157, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_129 :
    hr1l_00_odBoxOk 3
      ⟨4157, 4413, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_130 :
    hr1l_00_odBoxOk 3
      ⟨4413, 4669, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_131 :
    hr1l_00_odBoxOk 3
      ⟨4669, 4925, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_132 :
    hr1l_00_odBoxOk 3
      ⟨4925, 5181, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_133 :
    hr1l_00_odBoxOk 3
      ⟨5181, 5437, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_134 :
    hr1l_00_odBoxOk 3
      ⟨5437, 5693, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_135 :
    hr1l_00_odBoxOk 3
      ⟨5693, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 3
      48 1
      635 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 3
      48 1
      4 1 (hr1l_00_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_59 <|
  hr
private theorem hr1l_00_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 3
      48 1
      2493 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 3
      48 1
      635 128 (hr1l_00_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_119 <|
  hr
private theorem hr1l_00_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 3
      48 1
      2493 128 hr1l_00_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od3_135 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr1l_00_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 3
      48 1
      4 1 hr1l_00_od3_boxes = true :=
  hr1l_00_od3_ok_s0 <|
  hr1l_00_od3_ok_s1 <|
  hr1l_00_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
