/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00bbCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.517]x[1.373,1.3735]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9sbb_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00bb_od3_0 :
    m9sbb_00bb_odBoxOk 3
      ⟨128, 129, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_1 :
    m9sbb_00bb_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_2 :
    m9sbb_00bb_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_3 :
    m9sbb_00bb_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_4 :
    m9sbb_00bb_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_5 :
    m9sbb_00bb_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_6 :
    m9sbb_00bb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_7 :
    m9sbb_00bb_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_8 :
    m9sbb_00bb_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_9 :
    m9sbb_00bb_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_10 :
    m9sbb_00bb_odBoxOk 3
      ⟨138, 139, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_11 :
    m9sbb_00bb_odBoxOk 3
      ⟨278, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_12 :
    m9sbb_00bb_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_13 :
    m9sbb_00bb_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_14 :
    m9sbb_00bb_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_15 :
    m9sbb_00bb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_16 :
    m9sbb_00bb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_17 :
    m9sbb_00bb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_18 :
    m9sbb_00bb_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_19 :
    m9sbb_00bb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_20 :
    m9sbb_00bb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_21 :
    m9sbb_00bb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_22 :
    m9sbb_00bb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_23 :
    m9sbb_00bb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_24 :
    m9sbb_00bb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_25 :
    m9sbb_00bb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_26 :
    m9sbb_00bb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_27 :
    m9sbb_00bb_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_28 :
    m9sbb_00bb_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_29 :
    m9sbb_00bb_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_30 :
    m9sbb_00bb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_31 :
    m9sbb_00bb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_32 :
    m9sbb_00bb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_33 :
    m9sbb_00bb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_34 :
    m9sbb_00bb_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_35 :
    m9sbb_00bb_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_36 :
    m9sbb_00bb_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_37 :
    m9sbb_00bb_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_38 :
    m9sbb_00bb_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_39 :
    m9sbb_00bb_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_40 :
    m9sbb_00bb_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_41 :
    m9sbb_00bb_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_42 :
    m9sbb_00bb_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_43 :
    m9sbb_00bb_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_44 :
    m9sbb_00bb_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_45 :
    m9sbb_00bb_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_46 :
    m9sbb_00bb_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_47 :
    m9sbb_00bb_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_48 :
    m9sbb_00bb_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_49 :
    m9sbb_00bb_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_50 :
    m9sbb_00bb_odBoxOk 3
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_51 :
    m9sbb_00bb_odBoxOk 3
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_52 :
    m9sbb_00bb_odBoxOk 3
      ⟨607, 608, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_53 :
    m9sbb_00bb_odBoxOk 3
      ⟨608, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_54 :
    m9sbb_00bb_odBoxOk 3
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_55 :
    m9sbb_00bb_odBoxOk 3
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_56 :
    m9sbb_00bb_odBoxOk 3
      ⟨611, 612, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_57 :
    m9sbb_00bb_odBoxOk 3
      ⟨612, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_58 :
    m9sbb_00bb_odBoxOk 3
      ⟨613, 615, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_59 :
    m9sbb_00bb_odBoxOk 3
      ⟨615, 617, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_60 :
    m9sbb_00bb_odBoxOk 3
      ⟨617, 619, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_61 :
    m9sbb_00bb_odBoxOk 3
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_62 :
    m9sbb_00bb_odBoxOk 3
      ⟨621, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_63 :
    m9sbb_00bb_odBoxOk 3
      ⟨623, 625, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_64 :
    m9sbb_00bb_odBoxOk 3
      ⟨625, 627, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_65 :
    m9sbb_00bb_odBoxOk 3
      ⟨627, 629, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_66 :
    m9sbb_00bb_odBoxOk 3
      ⟨629, 631, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_67 :
    m9sbb_00bb_odBoxOk 3
      ⟨631, 633, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_68 :
    m9sbb_00bb_odBoxOk 3
      ⟨633, 635, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_69 :
    m9sbb_00bb_odBoxOk 3
      ⟨635, 637, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_70 :
    m9sbb_00bb_odBoxOk 3
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_71 :
    m9sbb_00bb_odBoxOk 3
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_72 :
    m9sbb_00bb_odBoxOk 3
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_73 :
    m9sbb_00bb_odBoxOk 3
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_74 :
    m9sbb_00bb_odBoxOk 3
      ⟨645, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_75 :
    m9sbb_00bb_odBoxOk 3
      ⟨647, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_76 :
    m9sbb_00bb_odBoxOk 3
      ⟨649, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_77 :
    m9sbb_00bb_odBoxOk 3
      ⟨651, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_78 :
    m9sbb_00bb_odBoxOk 3
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_79 :
    m9sbb_00bb_odBoxOk 3
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_80 :
    m9sbb_00bb_odBoxOk 3
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_81 :
    m9sbb_00bb_odBoxOk 3
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_82 :
    m9sbb_00bb_odBoxOk 3
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_83 :
    m9sbb_00bb_odBoxOk 3
      ⟨663, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_84 :
    m9sbb_00bb_odBoxOk 3
      ⟨665, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_85 :
    m9sbb_00bb_odBoxOk 3
      ⟨667, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_86 :
    m9sbb_00bb_odBoxOk 3
      ⟨669, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_87 :
    m9sbb_00bb_odBoxOk 3
      ⟨671, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_88 :
    m9sbb_00bb_odBoxOk 3
      ⟨673, 677, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_89 :
    m9sbb_00bb_odBoxOk 3
      ⟨677, 681, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_90 :
    m9sbb_00bb_odBoxOk 3
      ⟨681, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_91 :
    m9sbb_00bb_odBoxOk 3
      ⟨685, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_92 :
    m9sbb_00bb_odBoxOk 3
      ⟨689, 693, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_93 :
    m9sbb_00bb_odBoxOk 3
      ⟨693, 697, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_94 :
    m9sbb_00bb_odBoxOk 3
      ⟨697, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_95 :
    m9sbb_00bb_odBoxOk 3
      ⟨701, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_96 :
    m9sbb_00bb_odBoxOk 3
      ⟨705, 709, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_97 :
    m9sbb_00bb_odBoxOk 3
      ⟨709, 713, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_98 :
    m9sbb_00bb_odBoxOk 3
      ⟨713, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_99 :
    m9sbb_00bb_odBoxOk 3
      ⟨717, 721, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_100 :
    m9sbb_00bb_odBoxOk 3
      ⟨721, 729, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_101 :
    m9sbb_00bb_odBoxOk 3
      ⟨729, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_102 :
    m9sbb_00bb_odBoxOk 3
      ⟨737, 745, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_103 :
    m9sbb_00bb_odBoxOk 3
      ⟨745, 753, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_104 :
    m9sbb_00bb_odBoxOk 3
      ⟨753, 761, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_105 :
    m9sbb_00bb_odBoxOk 3
      ⟨761, 769, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_106 :
    m9sbb_00bb_odBoxOk 3
      ⟨769, 777, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_107 :
    m9sbb_00bb_odBoxOk 3
      ⟨777, 785, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_108 :
    m9sbb_00bb_odBoxOk 3
      ⟨785, 793, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_109 :
    m9sbb_00bb_odBoxOk 3
      ⟨793, 801, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_110 :
    m9sbb_00bb_odBoxOk 3
      ⟨801, 809, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_111 :
    m9sbb_00bb_odBoxOk 3
      ⟨809, 817, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_112 :
    m9sbb_00bb_odBoxOk 3
      ⟨817, 833, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_113 :
    m9sbb_00bb_odBoxOk 3
      ⟨833, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_114 :
    m9sbb_00bb_odBoxOk 3
      ⟨849, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_115 :
    m9sbb_00bb_odBoxOk 3
      ⟨865, 881, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_116 :
    m9sbb_00bb_odBoxOk 3
      ⟨881, 897, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_117 :
    m9sbb_00bb_odBoxOk 3
      ⟨897, 913, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_118 :
    m9sbb_00bb_odBoxOk 3
      ⟨913, 929, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_119 :
    m9sbb_00bb_odBoxOk 3
      ⟨929, 945, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_120 :
    m9sbb_00bb_odBoxOk 3
      ⟨945, 961, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_121 :
    m9sbb_00bb_odBoxOk 3
      ⟨961, 977, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_122 :
    m9sbb_00bb_odBoxOk 3
      ⟨977, 993, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_123 :
    m9sbb_00bb_odBoxOk 3
      ⟨993, 1009, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_124 :
    m9sbb_00bb_odBoxOk 3
      ⟨1009, 1025, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_125 :
    m9sbb_00bb_odBoxOk 3
      ⟨1025, 1041, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_126 :
    m9sbb_00bb_odBoxOk 3
      ⟨1041, 1057, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_127 :
    m9sbb_00bb_odBoxOk 3
      ⟨1057, 1089, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_128 :
    m9sbb_00bb_odBoxOk 3
      ⟨1089, 1121, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_129 :
    m9sbb_00bb_odBoxOk 3
      ⟨1121, 1153, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_130 :
    m9sbb_00bb_odBoxOk 3
      ⟨1153, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_131 :
    m9sbb_00bb_odBoxOk 3
      ⟨1185, 1217, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_132 :
    m9sbb_00bb_odBoxOk 3
      ⟨1217, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_133 :
    m9sbb_00bb_odBoxOk 3
      ⟨1249, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_134 :
    m9sbb_00bb_odBoxOk 3
      ⟨1281, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_135 :
    m9sbb_00bb_odBoxOk 3
      ⟨1313, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_136 :
    m9sbb_00bb_odBoxOk 3
      ⟨1345, 1377, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_137 :
    m9sbb_00bb_odBoxOk 3
      ⟨1377, 1409, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_138 :
    m9sbb_00bb_odBoxOk 3
      ⟨1409, 1441, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_139 :
    m9sbb_00bb_odBoxOk 3
      ⟨1441, 1473, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_140 :
    m9sbb_00bb_odBoxOk 3
      ⟨1473, 1505, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_141 :
    m9sbb_00bb_odBoxOk 3
      ⟨1505, 1537, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_142 :
    m9sbb_00bb_odBoxOk 3
      ⟨1537, 1569, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_143 :
    m9sbb_00bb_odBoxOk 3
      ⟨1569, 1601, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_144 :
    m9sbb_00bb_odBoxOk 3
      ⟨1601, 1633, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_145 :
    m9sbb_00bb_odBoxOk 3
      ⟨1633, 1665, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_146 :
    m9sbb_00bb_odBoxOk 3
      ⟨1665, 1697, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_147 :
    m9sbb_00bb_odBoxOk 3
      ⟨1697, 1729, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_148 :
    m9sbb_00bb_odBoxOk 3
      ⟨1729, 1761, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_149 :
    m9sbb_00bb_odBoxOk 3
      ⟨1761, 1793, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_150 :
    m9sbb_00bb_odBoxOk 3
      ⟨1793, 1825, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_151 :
    m9sbb_00bb_odBoxOk 3
      ⟨1825, 1857, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_152 :
    m9sbb_00bb_odBoxOk 3
      ⟨1857, 1889, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_153 :
    m9sbb_00bb_odBoxOk 3
      ⟨1889, 1953, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_154 :
    m9sbb_00bb_odBoxOk 3
      ⟨1953, 2017, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_155 :
    m9sbb_00bb_odBoxOk 3
      ⟨2017, 2081, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_156 :
    m9sbb_00bb_odBoxOk 3
      ⟨2081, 2145, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_157 :
    m9sbb_00bb_odBoxOk 3
      ⟨2145, 2209, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_158 :
    m9sbb_00bb_odBoxOk 3
      ⟨2209, 2273, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_159 :
    m9sbb_00bb_odBoxOk 3
      ⟨2273, 2337, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_160 :
    m9sbb_00bb_odBoxOk 3
      ⟨2337, 2401, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_161 :
    m9sbb_00bb_odBoxOk 3
      ⟨2401, 2465, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_162 :
    m9sbb_00bb_odBoxOk 3
      ⟨2465, 2529, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_163 :
    m9sbb_00bb_odBoxOk 3
      ⟨2529, 2593, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_164 :
    m9sbb_00bb_odBoxOk 3
      ⟨2593, 2657, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_165 :
    m9sbb_00bb_odBoxOk 3
      ⟨2657, 2785, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_166 :
    m9sbb_00bb_odBoxOk 3
      ⟨2785, 2913, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_167 :
    m9sbb_00bb_odBoxOk 3
      ⟨2913, 3041, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_168 :
    m9sbb_00bb_odBoxOk 3
      ⟨3041, 3169, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_169 :
    m9sbb_00bb_odBoxOk 3
      ⟨3169, 3297, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_170 :
    m9sbb_00bb_odBoxOk 3
      ⟨3297, 3425, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_171 :
    m9sbb_00bb_odBoxOk 3
      ⟨3425, 3553, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_172 :
    m9sbb_00bb_odBoxOk 3
      ⟨3553, 3681, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_173 :
    m9sbb_00bb_odBoxOk 3
      ⟨3681, 3809, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_174 :
    m9sbb_00bb_odBoxOk 3
      ⟨3809, 3937, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_175 :
    m9sbb_00bb_odBoxOk 3
      ⟨3937, 4193, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_176 :
    m9sbb_00bb_odBoxOk 3
      ⟨4193, 4449, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_177 :
    m9sbb_00bb_odBoxOk 3
      ⟨4449, 4705, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_178 :
    m9sbb_00bb_odBoxOk 3
      ⟨4705, 4961, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_179 :
    m9sbb_00bb_odBoxOk 3
      ⟨4961, 5217, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_180 :
    m9sbb_00bb_odBoxOk 3
      ⟨5217, 5473, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_181 :
    m9sbb_00bb_odBoxOk 3
      ⟨5473, 5729, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_182 :
    m9sbb_00bb_odBoxOk 3
      ⟨5729, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 3
      48 1
      617 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 3
      48 1
      4 1 (m9sbb_00bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_59 <|
  hr
private theorem m9sbb_00bb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 3
      48 1
      945 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 3
      48 1
      617 128 (m9sbb_00bb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_119 <|
  hr
private theorem m9sbb_00bb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 3
      48 1
      5217 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 3
      48 1
      945 128 (m9sbb_00bb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_179 <|
  hr
private theorem m9sbb_00bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 3
      48 1
      5217 128 m9sbb_00bb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od3_182 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sbb_00bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 3
      48 1
      4 1 m9sbb_00bb_od3_boxes = true :=
  m9sbb_00bb_od3_ok_s0 <|
  m9sbb_00bb_od3_ok_s1 <|
  m9sbb_00bb_od3_ok_s2 <|
  m9sbb_00bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
