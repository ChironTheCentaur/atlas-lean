/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA04aCore

/-!
# Mixed Odd Chunk 3 for `[0.516,0.5165]x[1.36,1.361563]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9aaa_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_04a_od3_0 :
    m9aaa_04a_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_1 :
    m9aaa_04a_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_2 :
    m9aaa_04a_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_3 :
    m9aaa_04a_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_4 :
    m9aaa_04a_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_5 :
    m9aaa_04a_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_6 :
    m9aaa_04a_odBoxOk 3
      ⟨134, 135, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_7 :
    m9aaa_04a_odBoxOk 3
      ⟨270, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_8 :
    m9aaa_04a_odBoxOk 3
      ⟨271, 272, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_9 :
    m9aaa_04a_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_10 :
    m9aaa_04a_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_11 :
    m9aaa_04a_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_12 :
    m9aaa_04a_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_13 :
    m9aaa_04a_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_14 :
    m9aaa_04a_odBoxOk 3
      ⟨277, 278, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_15 :
    m9aaa_04a_odBoxOk 3
      ⟨278, 279, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_16 :
    m9aaa_04a_odBoxOk 3
      ⟨279, 280, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_17 :
    m9aaa_04a_odBoxOk 3
      ⟨560, 561, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_18 :
    m9aaa_04a_odBoxOk 3
      ⟨561, 562, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_19 :
    m9aaa_04a_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_20 :
    m9aaa_04a_odBoxOk 3
      ⟨563, 564, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_21 :
    m9aaa_04a_odBoxOk 3
      ⟨564, 565, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_22 :
    m9aaa_04a_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_23 :
    m9aaa_04a_odBoxOk 3
      ⟨566, 567, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_24 :
    m9aaa_04a_odBoxOk 3
      ⟨567, 568, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_25 :
    m9aaa_04a_odBoxOk 3
      ⟨568, 569, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_26 :
    m9aaa_04a_odBoxOk 3
      ⟨569, 570, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_27 :
    m9aaa_04a_odBoxOk 3
      ⟨570, 571, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_28 :
    m9aaa_04a_odBoxOk 3
      ⟨571, 572, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_29 :
    m9aaa_04a_odBoxOk 3
      ⟨572, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_30 :
    m9aaa_04a_odBoxOk 3
      ⟨573, 575, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_31 :
    m9aaa_04a_odBoxOk 3
      ⟨575, 577, 128, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_32 :
    m9aaa_04a_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_33 :
    m9aaa_04a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_34 :
    m9aaa_04a_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_35 :
    m9aaa_04a_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_36 :
    m9aaa_04a_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_37 :
    m9aaa_04a_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_38 :
    m9aaa_04a_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_39 :
    m9aaa_04a_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_40 :
    m9aaa_04a_odBoxOk 3
      ⟨585, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_41 :
    m9aaa_04a_odBoxOk 3
      ⟨587, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_42 :
    m9aaa_04a_odBoxOk 3
      ⟨589, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_43 :
    m9aaa_04a_odBoxOk 3
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_44 :
    m9aaa_04a_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_45 :
    m9aaa_04a_odBoxOk 3
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_46 :
    m9aaa_04a_odBoxOk 3
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_47 :
    m9aaa_04a_odBoxOk 3
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_48 :
    m9aaa_04a_odBoxOk 3
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_49 :
    m9aaa_04a_odBoxOk 3
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_50 :
    m9aaa_04a_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_51 :
    m9aaa_04a_odBoxOk 3
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_52 :
    m9aaa_04a_odBoxOk 3
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_53 :
    m9aaa_04a_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_54 :
    m9aaa_04a_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_55 :
    m9aaa_04a_odBoxOk 3
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_56 :
    m9aaa_04a_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_57 :
    m9aaa_04a_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_58 :
    m9aaa_04a_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_59 :
    m9aaa_04a_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_60 :
    m9aaa_04a_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_61 :
    m9aaa_04a_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_62 :
    m9aaa_04a_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_63 :
    m9aaa_04a_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_64 :
    m9aaa_04a_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_65 :
    m9aaa_04a_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_66 :
    m9aaa_04a_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_67 :
    m9aaa_04a_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_68 :
    m9aaa_04a_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_69 :
    m9aaa_04a_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_70 :
    m9aaa_04a_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_71 :
    m9aaa_04a_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_72 :
    m9aaa_04a_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_73 :
    m9aaa_04a_odBoxOk 3
      ⟨651, 655, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_74 :
    m9aaa_04a_odBoxOk 3
      ⟨655, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_75 :
    m9aaa_04a_odBoxOk 3
      ⟨659, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_76 :
    m9aaa_04a_odBoxOk 3
      ⟨663, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_77 :
    m9aaa_04a_odBoxOk 3
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_78 :
    m9aaa_04a_odBoxOk 3
      ⟨671, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_79 :
    m9aaa_04a_odBoxOk 3
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_80 :
    m9aaa_04a_odBoxOk 3
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_81 :
    m9aaa_04a_odBoxOk 3
      ⟨683, 687, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_82 :
    m9aaa_04a_odBoxOk 3
      ⟨687, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_83 :
    m9aaa_04a_odBoxOk 3
      ⟨691, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_84 :
    m9aaa_04a_odBoxOk 3
      ⟨695, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_85 :
    m9aaa_04a_odBoxOk 3
      ⟨703, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_86 :
    m9aaa_04a_odBoxOk 3
      ⟨711, 719, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_87 :
    m9aaa_04a_odBoxOk 3
      ⟨719, 727, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_88 :
    m9aaa_04a_odBoxOk 3
      ⟨727, 735, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_89 :
    m9aaa_04a_odBoxOk 3
      ⟨735, 743, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_90 :
    m9aaa_04a_odBoxOk 3
      ⟨743, 751, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_91 :
    m9aaa_04a_odBoxOk 3
      ⟨751, 759, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_92 :
    m9aaa_04a_odBoxOk 3
      ⟨759, 775, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_93 :
    m9aaa_04a_odBoxOk 3
      ⟨775, 791, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_94 :
    m9aaa_04a_odBoxOk 3
      ⟨791, 807, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_95 :
    m9aaa_04a_odBoxOk 3
      ⟨807, 823, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_96 :
    m9aaa_04a_odBoxOk 3
      ⟨823, 839, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_97 :
    m9aaa_04a_odBoxOk 3
      ⟨839, 855, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_98 :
    m9aaa_04a_odBoxOk 3
      ⟨855, 871, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_99 :
    m9aaa_04a_odBoxOk 3
      ⟨871, 887, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_100 :
    m9aaa_04a_odBoxOk 3
      ⟨887, 903, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_101 :
    m9aaa_04a_odBoxOk 3
      ⟨903, 919, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_102 :
    m9aaa_04a_odBoxOk 3
      ⟨919, 951, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_103 :
    m9aaa_04a_odBoxOk 3
      ⟨951, 983, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_104 :
    m9aaa_04a_odBoxOk 3
      ⟨983, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_105 :
    m9aaa_04a_odBoxOk 3
      ⟨1015, 1047, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_106 :
    m9aaa_04a_odBoxOk 3
      ⟨1047, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_107 :
    m9aaa_04a_odBoxOk 3
      ⟨1079, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_108 :
    m9aaa_04a_odBoxOk 3
      ⟨1111, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_109 :
    m9aaa_04a_odBoxOk 3
      ⟨1143, 1175, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_110 :
    m9aaa_04a_odBoxOk 3
      ⟨1175, 1207, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_111 :
    m9aaa_04a_odBoxOk 3
      ⟨1207, 1239, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_112 :
    m9aaa_04a_odBoxOk 3
      ⟨1239, 1271, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_113 :
    m9aaa_04a_odBoxOk 3
      ⟨1271, 1303, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_114 :
    m9aaa_04a_odBoxOk 3
      ⟨1303, 1335, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_115 :
    m9aaa_04a_odBoxOk 3
      ⟨1335, 1367, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_116 :
    m9aaa_04a_odBoxOk 3
      ⟨1367, 1399, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_117 :
    m9aaa_04a_odBoxOk 3
      ⟨1399, 1431, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_118 :
    m9aaa_04a_odBoxOk 3
      ⟨1431, 1463, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_119 :
    m9aaa_04a_odBoxOk 3
      ⟨1463, 1495, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_120 :
    m9aaa_04a_odBoxOk 3
      ⟨1495, 1527, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_121 :
    m9aaa_04a_odBoxOk 3
      ⟨1527, 1559, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_122 :
    m9aaa_04a_odBoxOk 3
      ⟨1559, 1591, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_123 :
    m9aaa_04a_odBoxOk 3
      ⟨1591, 1623, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_124 :
    m9aaa_04a_odBoxOk 3
      ⟨1623, 1687, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_125 :
    m9aaa_04a_odBoxOk 3
      ⟨1687, 1751, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_126 :
    m9aaa_04a_odBoxOk 3
      ⟨1751, 1815, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_127 :
    m9aaa_04a_odBoxOk 3
      ⟨1815, 1879, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_128 :
    m9aaa_04a_odBoxOk 3
      ⟨1879, 1943, 128, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_129 :
    m9aaa_04a_odBoxOk 3
      ⟨1943, 2007, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_130 :
    m9aaa_04a_odBoxOk 3
      ⟨2007, 2071, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_131 :
    m9aaa_04a_odBoxOk 3
      ⟨2071, 2135, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_132 :
    m9aaa_04a_odBoxOk 3
      ⟨2135, 2199, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_133 :
    m9aaa_04a_odBoxOk 3
      ⟨2199, 2263, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_134 :
    m9aaa_04a_odBoxOk 3
      ⟨2263, 2327, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_135 :
    m9aaa_04a_odBoxOk 3
      ⟨2327, 2455, 128, 30, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_136 :
    m9aaa_04a_odBoxOk 3
      ⟨2455, 2583, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_137 :
    m9aaa_04a_odBoxOk 3
      ⟨2583, 2711, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_138 :
    m9aaa_04a_odBoxOk 3
      ⟨2711, 2839, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_139 :
    m9aaa_04a_odBoxOk 3
      ⟨2839, 2967, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_140 :
    m9aaa_04a_odBoxOk 3
      ⟨2967, 3095, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_141 :
    m9aaa_04a_odBoxOk 3
      ⟨3095, 3223, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_142 :
    m9aaa_04a_odBoxOk 3
      ⟨3223, 3351, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_143 :
    m9aaa_04a_odBoxOk 3
      ⟨3351, 3607, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_144 :
    m9aaa_04a_odBoxOk 3
      ⟨3607, 3863, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_145 :
    m9aaa_04a_odBoxOk 3
      ⟨3863, 4119, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_146 :
    m9aaa_04a_odBoxOk 3
      ⟨4119, 4375, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_147 :
    m9aaa_04a_odBoxOk 3
      ⟨4375, 4631, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_148 :
    m9aaa_04a_odBoxOk 3
      ⟨4631, 4887, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_149 :
    m9aaa_04a_odBoxOk 3
      ⟨4887, 5143, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_150 :
    m9aaa_04a_odBoxOk 3
      ⟨5143, 5655, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_151 :
    m9aaa_04a_odBoxOk 3
      ⟨5655, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 3
      48 1
      625 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 3
      48 1
      4 1 (m9aaa_04a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_59 <|
  hr
private theorem m9aaa_04a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 3
      48 1
      1495 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 3
      48 1
      625 128 (m9aaa_04a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_119 <|
  hr
private theorem m9aaa_04a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 3
      48 1
      1495 128 m9aaa_04a_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04a_od3_151 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_04a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 3
      48 1
      4 1 m9aaa_04a_od3_boxes = true :=
  m9aaa_04a_od3_ok_s0 <|
  m9aaa_04a_od3_ok_s1 <|
  m9aaa_04a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
