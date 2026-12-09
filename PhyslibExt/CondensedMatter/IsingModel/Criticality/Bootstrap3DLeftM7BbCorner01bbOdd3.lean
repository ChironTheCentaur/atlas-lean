/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner01bbCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.359375,1.36125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7bbco_01bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_01bb_od3_0 :
    m7bbco_01bb_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_1 :
    m7bbco_01bb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_2 :
    m7bbco_01bb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_3 :
    m7bbco_01bb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_4 :
    m7bbco_01bb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_5 :
    m7bbco_01bb_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_6 :
    m7bbco_01bb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_7 :
    m7bbco_01bb_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_8 :
    m7bbco_01bb_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_9 :
    m7bbco_01bb_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_10 :
    m7bbco_01bb_odBoxOk 3
      ⟨138, 139, 32, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_11 :
    m7bbco_01bb_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_12 :
    m7bbco_01bb_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_13 :
    m7bbco_01bb_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_14 :
    m7bbco_01bb_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_15 :
    m7bbco_01bb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_16 :
    m7bbco_01bb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_17 :
    m7bbco_01bb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_18 :
    m7bbco_01bb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_19 :
    m7bbco_01bb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_20 :
    m7bbco_01bb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_21 :
    m7bbco_01bb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_22 :
    m7bbco_01bb_odBoxOk 3
      ⟨577, 579, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_23 :
    m7bbco_01bb_odBoxOk 3
      ⟨579, 581, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_24 :
    m7bbco_01bb_odBoxOk 3
      ⟨581, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_25 :
    m7bbco_01bb_odBoxOk 3
      ⟨583, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_26 :
    m7bbco_01bb_odBoxOk 3
      ⟨585, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_27 :
    m7bbco_01bb_odBoxOk 3
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_28 :
    m7bbco_01bb_odBoxOk 3
      ⟨589, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_29 :
    m7bbco_01bb_odBoxOk 3
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_30 :
    m7bbco_01bb_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_31 :
    m7bbco_01bb_odBoxOk 3
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_32 :
    m7bbco_01bb_odBoxOk 3
      ⟨597, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_33 :
    m7bbco_01bb_odBoxOk 3
      ⟨599, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_34 :
    m7bbco_01bb_odBoxOk 3
      ⟨601, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_35 :
    m7bbco_01bb_odBoxOk 3
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_36 :
    m7bbco_01bb_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_37 :
    m7bbco_01bb_odBoxOk 3
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_38 :
    m7bbco_01bb_odBoxOk 3
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_39 :
    m7bbco_01bb_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_40 :
    m7bbco_01bb_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_41 :
    m7bbco_01bb_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_42 :
    m7bbco_01bb_odBoxOk 3
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_43 :
    m7bbco_01bb_odBoxOk 3
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_44 :
    m7bbco_01bb_odBoxOk 3
      ⟨621, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_45 :
    m7bbco_01bb_odBoxOk 3
      ⟨623, 625, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_46 :
    m7bbco_01bb_odBoxOk 3
      ⟨625, 627, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_47 :
    m7bbco_01bb_odBoxOk 3
      ⟨627, 629, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_48 :
    m7bbco_01bb_odBoxOk 3
      ⟨629, 631, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_49 :
    m7bbco_01bb_odBoxOk 3
      ⟨631, 633, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_50 :
    m7bbco_01bb_odBoxOk 3
      ⟨633, 635, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_51 :
    m7bbco_01bb_odBoxOk 3
      ⟨635, 637, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_52 :
    m7bbco_01bb_odBoxOk 3
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_53 :
    m7bbco_01bb_odBoxOk 3
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_54 :
    m7bbco_01bb_odBoxOk 3
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_55 :
    m7bbco_01bb_odBoxOk 3
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_56 :
    m7bbco_01bb_odBoxOk 3
      ⟨645, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_57 :
    m7bbco_01bb_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_58 :
    m7bbco_01bb_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_59 :
    m7bbco_01bb_odBoxOk 3
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_60 :
    m7bbco_01bb_odBoxOk 3
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_61 :
    m7bbco_01bb_odBoxOk 3
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_62 :
    m7bbco_01bb_odBoxOk 3
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_63 :
    m7bbco_01bb_odBoxOk 3
      ⟨659, 663, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_64 :
    m7bbco_01bb_odBoxOk 3
      ⟨663, 667, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_65 :
    m7bbco_01bb_odBoxOk 3
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_66 :
    m7bbco_01bb_odBoxOk 3
      ⟨671, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_67 :
    m7bbco_01bb_odBoxOk 3
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_68 :
    m7bbco_01bb_odBoxOk 3
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_69 :
    m7bbco_01bb_odBoxOk 3
      ⟨683, 687, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_70 :
    m7bbco_01bb_odBoxOk 3
      ⟨687, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_71 :
    m7bbco_01bb_odBoxOk 3
      ⟨691, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_72 :
    m7bbco_01bb_odBoxOk 3
      ⟨695, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_73 :
    m7bbco_01bb_odBoxOk 3
      ⟨703, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_74 :
    m7bbco_01bb_odBoxOk 3
      ⟨711, 719, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_75 :
    m7bbco_01bb_odBoxOk 3
      ⟨719, 727, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_76 :
    m7bbco_01bb_odBoxOk 3
      ⟨727, 735, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_77 :
    m7bbco_01bb_odBoxOk 3
      ⟨735, 743, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_78 :
    m7bbco_01bb_odBoxOk 3
      ⟨743, 751, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_79 :
    m7bbco_01bb_odBoxOk 3
      ⟨751, 759, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_80 :
    m7bbco_01bb_odBoxOk 3
      ⟨759, 775, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_81 :
    m7bbco_01bb_odBoxOk 3
      ⟨775, 791, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_82 :
    m7bbco_01bb_odBoxOk 3
      ⟨791, 807, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_83 :
    m7bbco_01bb_odBoxOk 3
      ⟨807, 823, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_84 :
    m7bbco_01bb_odBoxOk 3
      ⟨823, 839, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_85 :
    m7bbco_01bb_odBoxOk 3
      ⟨839, 855, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_86 :
    m7bbco_01bb_odBoxOk 3
      ⟨855, 871, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_87 :
    m7bbco_01bb_odBoxOk 3
      ⟨871, 887, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_88 :
    m7bbco_01bb_odBoxOk 3
      ⟨887, 919, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_89 :
    m7bbco_01bb_odBoxOk 3
      ⟨919, 951, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_90 :
    m7bbco_01bb_odBoxOk 3
      ⟨951, 983, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_91 :
    m7bbco_01bb_odBoxOk 3
      ⟨983, 1015, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_92 :
    m7bbco_01bb_odBoxOk 3
      ⟨1015, 1047, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_93 :
    m7bbco_01bb_odBoxOk 3
      ⟨1047, 1079, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_94 :
    m7bbco_01bb_odBoxOk 3
      ⟨1079, 1111, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_95 :
    m7bbco_01bb_odBoxOk 3
      ⟨1111, 1143, 128, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_96 :
    m7bbco_01bb_odBoxOk 3
      ⟨1143, 1175, 128, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_97 :
    m7bbco_01bb_odBoxOk 3
      ⟨1175, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_98 :
    m7bbco_01bb_odBoxOk 3
      ⟨1239, 1303, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_99 :
    m7bbco_01bb_odBoxOk 3
      ⟨1303, 1367, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_100 :
    m7bbco_01bb_odBoxOk 3
      ⟨1367, 1431, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_101 :
    m7bbco_01bb_odBoxOk 3
      ⟨1431, 1495, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_102 :
    m7bbco_01bb_odBoxOk 3
      ⟨1495, 1559, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_103 :
    m7bbco_01bb_odBoxOk 3
      ⟨1559, 1623, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_104 :
    m7bbco_01bb_odBoxOk 3
      ⟨1623, 1687, 128, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_105 :
    m7bbco_01bb_odBoxOk 3
      ⟨1687, 1751, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_106 :
    m7bbco_01bb_odBoxOk 3
      ⟨1751, 1879, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_107 :
    m7bbco_01bb_odBoxOk 3
      ⟨1879, 2007, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_108 :
    m7bbco_01bb_odBoxOk 3
      ⟨2007, 2135, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_109 :
    m7bbco_01bb_odBoxOk 3
      ⟨2135, 2263, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_110 :
    m7bbco_01bb_odBoxOk 3
      ⟨2263, 2391, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_111 :
    m7bbco_01bb_odBoxOk 3
      ⟨2391, 2519, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_112 :
    m7bbco_01bb_odBoxOk 3
      ⟨2519, 2647, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_113 :
    m7bbco_01bb_odBoxOk 3
      ⟨2647, 2775, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_114 :
    m7bbco_01bb_odBoxOk 3
      ⟨2775, 2903, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_115 :
    m7bbco_01bb_odBoxOk 3
      ⟨2903, 3159, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_116 :
    m7bbco_01bb_odBoxOk 3
      ⟨3159, 3415, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_117 :
    m7bbco_01bb_odBoxOk 3
      ⟨3415, 3671, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_118 :
    m7bbco_01bb_odBoxOk 3
      ⟨3671, 3927, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_119 :
    m7bbco_01bb_odBoxOk 3
      ⟨3927, 4183, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_120 :
    m7bbco_01bb_odBoxOk 3
      ⟨4183, 4439, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_121 :
    m7bbco_01bb_odBoxOk 3
      ⟨4439, 4695, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_122 :
    m7bbco_01bb_odBoxOk 3
      ⟨4695, 4951, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_123 :
    m7bbco_01bb_odBoxOk 3
      ⟨4951, 5207, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_124 :
    m7bbco_01bb_odBoxOk 3
      ⟨5207, 5719, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_125 :
    m7bbco_01bb_odBoxOk 3
      ⟨5719, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 3
      48 1
      653 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 3
      48 1
      4 1 (m7bbco_01bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_59 <|
  hr
private theorem m7bbco_01bb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 3
      48 1
      4183 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 3
      48 1
      653 128 (m7bbco_01bb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_119 <|
  hr
private theorem m7bbco_01bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 3
      48 1
      4183 128 m7bbco_01bb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od3_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_01bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 3
      48 1
      4 1 m7bbco_01bb_od3_boxes = true :=
  m7bbco_01bb_od3_ok_s0 <|
  m7bbco_01bb_od3_ok_s1 <|
  m7bbco_01bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
