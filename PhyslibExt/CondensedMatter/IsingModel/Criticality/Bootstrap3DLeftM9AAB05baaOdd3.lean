/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB05baaCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.367813,1.368594]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9aab_05baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_05baa_od3_0 :
    m9aab_05baa_odBoxOk 3
      ⟨128, 129, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_1 :
    m9aab_05baa_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_2 :
    m9aab_05baa_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_3 :
    m9aab_05baa_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_4 :
    m9aab_05baa_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_5 :
    m9aab_05baa_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_6 :
    m9aab_05baa_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_7 :
    m9aab_05baa_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_8 :
    m9aab_05baa_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_9 :
    m9aab_05baa_odBoxOk 3
      ⟨137, 138, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_10 :
    m9aab_05baa_odBoxOk 3
      ⟨276, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_11 :
    m9aab_05baa_odBoxOk 3
      ⟨277, 278, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_12 :
    m9aab_05baa_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_13 :
    m9aab_05baa_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_14 :
    m9aab_05baa_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_15 :
    m9aab_05baa_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_16 :
    m9aab_05baa_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_17 :
    m9aab_05baa_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_18 :
    m9aab_05baa_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_19 :
    m9aab_05baa_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_20 :
    m9aab_05baa_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_21 :
    m9aab_05baa_odBoxOk 3
      ⟨287, 288, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_22 :
    m9aab_05baa_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_23 :
    m9aab_05baa_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_24 :
    m9aab_05baa_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_25 :
    m9aab_05baa_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_26 :
    m9aab_05baa_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_27 :
    m9aab_05baa_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_28 :
    m9aab_05baa_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_29 :
    m9aab_05baa_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_30 :
    m9aab_05baa_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_31 :
    m9aab_05baa_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_32 :
    m9aab_05baa_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_33 :
    m9aab_05baa_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_34 :
    m9aab_05baa_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_35 :
    m9aab_05baa_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_36 :
    m9aab_05baa_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_37 :
    m9aab_05baa_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_38 :
    m9aab_05baa_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_39 :
    m9aab_05baa_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_40 :
    m9aab_05baa_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_41 :
    m9aab_05baa_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_42 :
    m9aab_05baa_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_43 :
    m9aab_05baa_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_44 :
    m9aab_05baa_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_45 :
    m9aab_05baa_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_46 :
    m9aab_05baa_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_47 :
    m9aab_05baa_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_48 :
    m9aab_05baa_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_49 :
    m9aab_05baa_odBoxOk 3
      ⟨603, 605, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_50 :
    m9aab_05baa_odBoxOk 3
      ⟨605, 607, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_51 :
    m9aab_05baa_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_52 :
    m9aab_05baa_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_53 :
    m9aab_05baa_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_54 :
    m9aab_05baa_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_55 :
    m9aab_05baa_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_56 :
    m9aab_05baa_odBoxOk 3
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_57 :
    m9aab_05baa_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_58 :
    m9aab_05baa_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_59 :
    m9aab_05baa_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_60 :
    m9aab_05baa_odBoxOk 3
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_61 :
    m9aab_05baa_odBoxOk 3
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_62 :
    m9aab_05baa_odBoxOk 3
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_63 :
    m9aab_05baa_odBoxOk 3
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_64 :
    m9aab_05baa_odBoxOk 3
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_65 :
    m9aab_05baa_odBoxOk 3
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_66 :
    m9aab_05baa_odBoxOk 3
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_67 :
    m9aab_05baa_odBoxOk 3
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_68 :
    m9aab_05baa_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_69 :
    m9aab_05baa_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_70 :
    m9aab_05baa_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_71 :
    m9aab_05baa_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_72 :
    m9aab_05baa_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_73 :
    m9aab_05baa_odBoxOk 3
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_74 :
    m9aab_05baa_odBoxOk 3
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_75 :
    m9aab_05baa_odBoxOk 3
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_76 :
    m9aab_05baa_odBoxOk 3
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_77 :
    m9aab_05baa_odBoxOk 3
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_78 :
    m9aab_05baa_odBoxOk 3
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_79 :
    m9aab_05baa_odBoxOk 3
      ⟨663, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_80 :
    m9aab_05baa_odBoxOk 3
      ⟨665, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_81 :
    m9aab_05baa_odBoxOk 3
      ⟨667, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_82 :
    m9aab_05baa_odBoxOk 3
      ⟨669, 673, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_83 :
    m9aab_05baa_odBoxOk 3
      ⟨673, 677, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_84 :
    m9aab_05baa_odBoxOk 3
      ⟨677, 681, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_85 :
    m9aab_05baa_odBoxOk 3
      ⟨681, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_86 :
    m9aab_05baa_odBoxOk 3
      ⟨685, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_87 :
    m9aab_05baa_odBoxOk 3
      ⟨689, 693, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_88 :
    m9aab_05baa_odBoxOk 3
      ⟨693, 697, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_89 :
    m9aab_05baa_odBoxOk 3
      ⟨697, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_90 :
    m9aab_05baa_odBoxOk 3
      ⟨701, 705, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_91 :
    m9aab_05baa_odBoxOk 3
      ⟨705, 709, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_92 :
    m9aab_05baa_odBoxOk 3
      ⟨709, 713, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_93 :
    m9aab_05baa_odBoxOk 3
      ⟨713, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_94 :
    m9aab_05baa_odBoxOk 3
      ⟨717, 721, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_95 :
    m9aab_05baa_odBoxOk 3
      ⟨721, 729, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_96 :
    m9aab_05baa_odBoxOk 3
      ⟨729, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_97 :
    m9aab_05baa_odBoxOk 3
      ⟨737, 745, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_98 :
    m9aab_05baa_odBoxOk 3
      ⟨745, 753, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_99 :
    m9aab_05baa_odBoxOk 3
      ⟨753, 761, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_100 :
    m9aab_05baa_odBoxOk 3
      ⟨761, 769, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_101 :
    m9aab_05baa_odBoxOk 3
      ⟨769, 777, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_102 :
    m9aab_05baa_odBoxOk 3
      ⟨777, 785, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_103 :
    m9aab_05baa_odBoxOk 3
      ⟨785, 793, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_104 :
    m9aab_05baa_odBoxOk 3
      ⟨793, 801, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_105 :
    m9aab_05baa_odBoxOk 3
      ⟨801, 809, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_106 :
    m9aab_05baa_odBoxOk 3
      ⟨809, 825, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_107 :
    m9aab_05baa_odBoxOk 3
      ⟨825, 841, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_108 :
    m9aab_05baa_odBoxOk 3
      ⟨841, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_109 :
    m9aab_05baa_odBoxOk 3
      ⟨857, 873, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_110 :
    m9aab_05baa_odBoxOk 3
      ⟨873, 889, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_111 :
    m9aab_05baa_odBoxOk 3
      ⟨889, 905, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_112 :
    m9aab_05baa_odBoxOk 3
      ⟨905, 921, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_113 :
    m9aab_05baa_odBoxOk 3
      ⟨921, 937, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_114 :
    m9aab_05baa_odBoxOk 3
      ⟨937, 953, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_115 :
    m9aab_05baa_odBoxOk 3
      ⟨953, 969, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_116 :
    m9aab_05baa_odBoxOk 3
      ⟨969, 985, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_117 :
    m9aab_05baa_odBoxOk 3
      ⟨985, 1001, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_118 :
    m9aab_05baa_odBoxOk 3
      ⟨1001, 1017, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_119 :
    m9aab_05baa_odBoxOk 3
      ⟨1017, 1033, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_120 :
    m9aab_05baa_odBoxOk 3
      ⟨1033, 1049, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_121 :
    m9aab_05baa_odBoxOk 3
      ⟨1049, 1081, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_122 :
    m9aab_05baa_odBoxOk 3
      ⟨1081, 1113, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_123 :
    m9aab_05baa_odBoxOk 3
      ⟨1113, 1145, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_124 :
    m9aab_05baa_odBoxOk 3
      ⟨1145, 1177, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_125 :
    m9aab_05baa_odBoxOk 3
      ⟨1177, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_126 :
    m9aab_05baa_odBoxOk 3
      ⟨1209, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_127 :
    m9aab_05baa_odBoxOk 3
      ⟨1241, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_128 :
    m9aab_05baa_odBoxOk 3
      ⟨1273, 1305, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_129 :
    m9aab_05baa_odBoxOk 3
      ⟨1305, 1337, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_130 :
    m9aab_05baa_odBoxOk 3
      ⟨1337, 1369, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_131 :
    m9aab_05baa_odBoxOk 3
      ⟨1369, 1401, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_132 :
    m9aab_05baa_odBoxOk 3
      ⟨1401, 1433, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_133 :
    m9aab_05baa_odBoxOk 3
      ⟨1433, 1465, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_134 :
    m9aab_05baa_odBoxOk 3
      ⟨1465, 1497, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_135 :
    m9aab_05baa_odBoxOk 3
      ⟨1497, 1529, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_136 :
    m9aab_05baa_odBoxOk 3
      ⟨1529, 1561, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_137 :
    m9aab_05baa_odBoxOk 3
      ⟨1561, 1593, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_138 :
    m9aab_05baa_odBoxOk 3
      ⟨1593, 1625, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_139 :
    m9aab_05baa_odBoxOk 3
      ⟨1625, 1657, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_140 :
    m9aab_05baa_odBoxOk 3
      ⟨1657, 1689, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_141 :
    m9aab_05baa_odBoxOk 3
      ⟨1689, 1721, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_142 :
    m9aab_05baa_odBoxOk 3
      ⟨1721, 1753, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_143 :
    m9aab_05baa_odBoxOk 3
      ⟨1753, 1785, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_144 :
    m9aab_05baa_odBoxOk 3
      ⟨1785, 1817, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_145 :
    m9aab_05baa_odBoxOk 3
      ⟨1817, 1849, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_146 :
    m9aab_05baa_odBoxOk 3
      ⟨1849, 1881, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_147 :
    m9aab_05baa_odBoxOk 3
      ⟨1881, 1945, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_148 :
    m9aab_05baa_odBoxOk 3
      ⟨1945, 2009, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_149 :
    m9aab_05baa_odBoxOk 3
      ⟨2009, 2073, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_150 :
    m9aab_05baa_odBoxOk 3
      ⟨2073, 2137, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_151 :
    m9aab_05baa_odBoxOk 3
      ⟨2137, 2201, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_152 :
    m9aab_05baa_odBoxOk 3
      ⟨2201, 2265, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_153 :
    m9aab_05baa_odBoxOk 3
      ⟨2265, 2329, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_154 :
    m9aab_05baa_odBoxOk 3
      ⟨2329, 2393, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_155 :
    m9aab_05baa_odBoxOk 3
      ⟨2393, 2457, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_156 :
    m9aab_05baa_odBoxOk 3
      ⟨2457, 2521, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_157 :
    m9aab_05baa_odBoxOk 3
      ⟨2521, 2585, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_158 :
    m9aab_05baa_odBoxOk 3
      ⟨2585, 2649, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_159 :
    m9aab_05baa_odBoxOk 3
      ⟨2649, 2777, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_160 :
    m9aab_05baa_odBoxOk 3
      ⟨2777, 2905, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_161 :
    m9aab_05baa_odBoxOk 3
      ⟨2905, 3033, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_162 :
    m9aab_05baa_odBoxOk 3
      ⟨3033, 3161, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_163 :
    m9aab_05baa_odBoxOk 3
      ⟨3161, 3289, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_164 :
    m9aab_05baa_odBoxOk 3
      ⟨3289, 3417, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_165 :
    m9aab_05baa_odBoxOk 3
      ⟨3417, 3545, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_166 :
    m9aab_05baa_odBoxOk 3
      ⟨3545, 3673, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_167 :
    m9aab_05baa_odBoxOk 3
      ⟨3673, 3801, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_168 :
    m9aab_05baa_odBoxOk 3
      ⟨3801, 3929, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_169 :
    m9aab_05baa_odBoxOk 3
      ⟨3929, 4185, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_170 :
    m9aab_05baa_odBoxOk 3
      ⟨4185, 4441, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_171 :
    m9aab_05baa_odBoxOk 3
      ⟨4441, 4697, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_172 :
    m9aab_05baa_odBoxOk 3
      ⟨4697, 4953, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_173 :
    m9aab_05baa_odBoxOk 3
      ⟨4953, 5209, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_174 :
    m9aab_05baa_odBoxOk 3
      ⟨5209, 5465, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_175 :
    m9aab_05baa_odBoxOk 3
      ⟨5465, 5721, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_176 :
    m9aab_05baa_odBoxOk 3
      ⟨5721, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05baa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 3
      48 1
      625 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 3
      48 1
      4 1 (m9aab_05baa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_59 <|
  hr
private theorem m9aab_05baa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 3
      48 1
      1033 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 3
      48 1
      625 128 (m9aab_05baa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_119 <|
  hr
private theorem m9aab_05baa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 3
      48 1
      1033 128 m9aab_05baa_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05baa_od3_176 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_05baa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05baa_pPos m9aab_05baa_pNeg m9aab_05baa_pPosCol m9aab_05baa_pNegCol
      16528 16536 43770 43795 32000 3
      48 1
      4 1 m9aab_05baa_od3_boxes = true :=
  m9aab_05baa_od3_ok_s0 <|
  m9aab_05baa_od3_ok_s1 <|
  m9aab_05baa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
