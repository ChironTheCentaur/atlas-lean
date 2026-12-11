/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9B5SL04Core

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.517]x[1.3775,1.378203]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9b5sl_04` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9b5sl_04_od3_0 :
    m9b5sl_04_odBoxOk 3
      ⟨128, 129, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_1 :
    m9b5sl_04_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_2 :
    m9b5sl_04_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_3 :
    m9b5sl_04_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_4 :
    m9b5sl_04_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_5 :
    m9b5sl_04_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_6 :
    m9b5sl_04_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_7 :
    m9b5sl_04_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_8 :
    m9b5sl_04_odBoxOk 3
      ⟨136, 137, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_9 :
    m9b5sl_04_odBoxOk 3
      ⟨274, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_10 :
    m9b5sl_04_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_11 :
    m9b5sl_04_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_12 :
    m9b5sl_04_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_13 :
    m9b5sl_04_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_14 :
    m9b5sl_04_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_15 :
    m9b5sl_04_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_16 :
    m9b5sl_04_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_17 :
    m9b5sl_04_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_18 :
    m9b5sl_04_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_19 :
    m9b5sl_04_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_20 :
    m9b5sl_04_odBoxOk 3
      ⟨285, 286, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_21 :
    m9b5sl_04_odBoxOk 3
      ⟨286, 287, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_22 :
    m9b5sl_04_odBoxOk 3
      ⟨287, 288, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_23 :
    m9b5sl_04_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_24 :
    m9b5sl_04_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_25 :
    m9b5sl_04_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_26 :
    m9b5sl_04_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_27 :
    m9b5sl_04_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_28 :
    m9b5sl_04_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_29 :
    m9b5sl_04_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_30 :
    m9b5sl_04_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_31 :
    m9b5sl_04_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_32 :
    m9b5sl_04_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_33 :
    m9b5sl_04_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_34 :
    m9b5sl_04_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_35 :
    m9b5sl_04_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_36 :
    m9b5sl_04_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_37 :
    m9b5sl_04_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_38 :
    m9b5sl_04_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_39 :
    m9b5sl_04_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_40 :
    m9b5sl_04_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_41 :
    m9b5sl_04_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_42 :
    m9b5sl_04_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_43 :
    m9b5sl_04_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_44 :
    m9b5sl_04_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_45 :
    m9b5sl_04_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_46 :
    m9b5sl_04_odBoxOk 3
      ⟨599, 601, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_47 :
    m9b5sl_04_odBoxOk 3
      ⟨601, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_48 :
    m9b5sl_04_odBoxOk 3
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_49 :
    m9b5sl_04_odBoxOk 3
      ⟨605, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_50 :
    m9b5sl_04_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_51 :
    m9b5sl_04_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_52 :
    m9b5sl_04_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_53 :
    m9b5sl_04_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_54 :
    m9b5sl_04_odBoxOk 3
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_55 :
    m9b5sl_04_odBoxOk 3
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_56 :
    m9b5sl_04_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_57 :
    m9b5sl_04_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_58 :
    m9b5sl_04_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_59 :
    m9b5sl_04_odBoxOk 3
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_60 :
    m9b5sl_04_odBoxOk 3
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_61 :
    m9b5sl_04_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_62 :
    m9b5sl_04_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_63 :
    m9b5sl_04_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_64 :
    m9b5sl_04_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_65 :
    m9b5sl_04_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_66 :
    m9b5sl_04_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_67 :
    m9b5sl_04_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_68 :
    m9b5sl_04_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_69 :
    m9b5sl_04_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_70 :
    m9b5sl_04_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_71 :
    m9b5sl_04_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_72 :
    m9b5sl_04_odBoxOk 3
      ⟨651, 655, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_73 :
    m9b5sl_04_odBoxOk 3
      ⟨655, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_74 :
    m9b5sl_04_odBoxOk 3
      ⟨659, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_75 :
    m9b5sl_04_odBoxOk 3
      ⟨663, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_76 :
    m9b5sl_04_odBoxOk 3
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_77 :
    m9b5sl_04_odBoxOk 3
      ⟨671, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_78 :
    m9b5sl_04_odBoxOk 3
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_79 :
    m9b5sl_04_odBoxOk 3
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_80 :
    m9b5sl_04_odBoxOk 3
      ⟨683, 687, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_81 :
    m9b5sl_04_odBoxOk 3
      ⟨687, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_82 :
    m9b5sl_04_odBoxOk 3
      ⟨691, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_83 :
    m9b5sl_04_odBoxOk 3
      ⟨695, 699, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_84 :
    m9b5sl_04_odBoxOk 3
      ⟨699, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_85 :
    m9b5sl_04_odBoxOk 3
      ⟨707, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_86 :
    m9b5sl_04_odBoxOk 3
      ⟨715, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_87 :
    m9b5sl_04_odBoxOk 3
      ⟨723, 731, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_88 :
    m9b5sl_04_odBoxOk 3
      ⟨731, 739, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_89 :
    m9b5sl_04_odBoxOk 3
      ⟨739, 747, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_90 :
    m9b5sl_04_odBoxOk 3
      ⟨747, 755, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_91 :
    m9b5sl_04_odBoxOk 3
      ⟨755, 763, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_92 :
    m9b5sl_04_odBoxOk 3
      ⟨763, 771, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_93 :
    m9b5sl_04_odBoxOk 3
      ⟨771, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_94 :
    m9b5sl_04_odBoxOk 3
      ⟨787, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_95 :
    m9b5sl_04_odBoxOk 3
      ⟨803, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_96 :
    m9b5sl_04_odBoxOk 3
      ⟨819, 835, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_97 :
    m9b5sl_04_odBoxOk 3
      ⟨835, 851, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_98 :
    m9b5sl_04_odBoxOk 3
      ⟨851, 867, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_99 :
    m9b5sl_04_odBoxOk 3
      ⟨867, 883, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_100 :
    m9b5sl_04_odBoxOk 3
      ⟨883, 899, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_101 :
    m9b5sl_04_odBoxOk 3
      ⟨899, 915, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_102 :
    m9b5sl_04_odBoxOk 3
      ⟨915, 931, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_103 :
    m9b5sl_04_odBoxOk 3
      ⟨931, 947, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_104 :
    m9b5sl_04_odBoxOk 3
      ⟨947, 979, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_105 :
    m9b5sl_04_odBoxOk 3
      ⟨979, 1011, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_106 :
    m9b5sl_04_odBoxOk 3
      ⟨1011, 1043, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_107 :
    m9b5sl_04_odBoxOk 3
      ⟨1043, 1075, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_108 :
    m9b5sl_04_odBoxOk 3
      ⟨1075, 1107, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_109 :
    m9b5sl_04_odBoxOk 3
      ⟨1107, 1139, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_110 :
    m9b5sl_04_odBoxOk 3
      ⟨1139, 1171, 128, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_111 :
    m9b5sl_04_odBoxOk 3
      ⟨1171, 1203, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_112 :
    m9b5sl_04_odBoxOk 3
      ⟨1203, 1235, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_113 :
    m9b5sl_04_odBoxOk 3
      ⟨1235, 1267, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_114 :
    m9b5sl_04_odBoxOk 3
      ⟨1267, 1299, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_115 :
    m9b5sl_04_odBoxOk 3
      ⟨1299, 1331, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_116 :
    m9b5sl_04_odBoxOk 3
      ⟨1331, 1363, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_117 :
    m9b5sl_04_odBoxOk 3
      ⟨1363, 1395, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_118 :
    m9b5sl_04_odBoxOk 3
      ⟨1395, 1427, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_119 :
    m9b5sl_04_odBoxOk 3
      ⟨1427, 1459, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_120 :
    m9b5sl_04_odBoxOk 3
      ⟨1459, 1491, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_121 :
    m9b5sl_04_odBoxOk 3
      ⟨1491, 1523, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_122 :
    m9b5sl_04_odBoxOk 3
      ⟨1523, 1587, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_123 :
    m9b5sl_04_odBoxOk 3
      ⟨1587, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_124 :
    m9b5sl_04_odBoxOk 3
      ⟨1651, 1715, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_125 :
    m9b5sl_04_odBoxOk 3
      ⟨1715, 1779, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_126 :
    m9b5sl_04_odBoxOk 3
      ⟨1779, 1843, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_127 :
    m9b5sl_04_odBoxOk 3
      ⟨1843, 1907, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_128 :
    m9b5sl_04_odBoxOk 3
      ⟨1907, 1971, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_129 :
    m9b5sl_04_odBoxOk 3
      ⟨1971, 2035, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_130 :
    m9b5sl_04_odBoxOk 3
      ⟨2035, 2099, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_131 :
    m9b5sl_04_odBoxOk 3
      ⟨2099, 2163, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_132 :
    m9b5sl_04_odBoxOk 3
      ⟨2163, 2227, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_133 :
    m9b5sl_04_odBoxOk 3
      ⟨2227, 2291, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_134 :
    m9b5sl_04_odBoxOk 3
      ⟨2291, 2355, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_135 :
    m9b5sl_04_odBoxOk 3
      ⟨2355, 2419, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_136 :
    m9b5sl_04_odBoxOk 3
      ⟨2419, 2483, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_137 :
    m9b5sl_04_odBoxOk 3
      ⟨2483, 2611, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_138 :
    m9b5sl_04_odBoxOk 3
      ⟨2611, 2739, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_139 :
    m9b5sl_04_odBoxOk 3
      ⟨2739, 2867, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_140 :
    m9b5sl_04_odBoxOk 3
      ⟨2867, 2995, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_141 :
    m9b5sl_04_odBoxOk 3
      ⟨2995, 3123, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_142 :
    m9b5sl_04_odBoxOk 3
      ⟨3123, 3251, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_143 :
    m9b5sl_04_odBoxOk 3
      ⟨3251, 3379, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_144 :
    m9b5sl_04_odBoxOk 3
      ⟨3379, 3507, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_145 :
    m9b5sl_04_odBoxOk 3
      ⟨3507, 3635, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_146 :
    m9b5sl_04_odBoxOk 3
      ⟨3635, 3763, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_147 :
    m9b5sl_04_odBoxOk 3
      ⟨3763, 4019, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_148 :
    m9b5sl_04_odBoxOk 3
      ⟨4019, 4275, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_149 :
    m9b5sl_04_odBoxOk 3
      ⟨4275, 4531, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_150 :
    m9b5sl_04_odBoxOk 3
      ⟨4531, 4787, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_151 :
    m9b5sl_04_odBoxOk 3
      ⟨4787, 5043, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_152 :
    m9b5sl_04_odBoxOk 3
      ⟨5043, 5299, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_153 :
    m9b5sl_04_odBoxOk 3
      ⟨5299, 5555, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_154 :
    m9b5sl_04_odBoxOk 3
      ⟨5555, 5811, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_155 :
    m9b5sl_04_odBoxOk 3
      ⟨5811, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_04_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_04_pPos m9b5sl_04_pNeg m9b5sl_04_pPosCol m9b5sl_04_pNegCol
      33072 33088 88160 88205 64000 3
      48 1
      627 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_04_pPos m9b5sl_04_pNeg m9b5sl_04_pPosCol m9b5sl_04_pNegCol
      33072 33088 88160 88205 64000 3
      48 1
      4 1 (m9b5sl_04_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_59 <|
  hr
private theorem m9b5sl_04_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_04_pPos m9b5sl_04_pNeg m9b5sl_04_pPosCol m9b5sl_04_pNegCol
      33072 33088 88160 88205 64000 3
      48 1
      1459 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_04_pPos m9b5sl_04_pNeg m9b5sl_04_pPosCol m9b5sl_04_pNegCol
      33072 33088 88160 88205 64000 3
      48 1
      627 128 (m9b5sl_04_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_119 <|
  hr
private theorem m9b5sl_04_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_04_pPos m9b5sl_04_pNeg m9b5sl_04_pPosCol m9b5sl_04_pNegCol
      33072 33088 88160 88205 64000 3
      48 1
      1459 128 m9b5sl_04_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_04_od3_155 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9b5sl_04_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_04_pPos m9b5sl_04_pNeg m9b5sl_04_pPosCol m9b5sl_04_pNegCol
      33072 33088 88160 88205 64000 3
      48 1
      4 1 m9b5sl_04_od3_boxes = true :=
  m9b5sl_04_od3_ok_s0 <|
  m9b5sl_04_od3_ok_s1 <|
  m9b5sl_04_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
