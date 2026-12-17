/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.5184]x[1.320625,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b4_00ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababb_od3_0 :
    b4_00ababb_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_1 :
    b4_00ababb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_2 :
    b4_00ababb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_3 :
    b4_00ababb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_4 :
    b4_00ababb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_5 :
    b4_00ababb_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_6 :
    b4_00ababb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_7 :
    b4_00ababb_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_8 :
    b4_00ababb_odBoxOk 3
      ⟨272, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_9 :
    b4_00ababb_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_10 :
    b4_00ababb_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_11 :
    b4_00ababb_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_12 :
    b4_00ababb_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_13 :
    b4_00ababb_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_14 :
    b4_00ababb_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_15 :
    b4_00ababb_odBoxOk 3
      ⟨558, 559, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_16 :
    b4_00ababb_odBoxOk 3
      ⟨559, 560, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_17 :
    b4_00ababb_odBoxOk 3
      ⟨560, 561, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_18 :
    b4_00ababb_odBoxOk 3
      ⟨561, 562, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_19 :
    b4_00ababb_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_20 :
    b4_00ababb_odBoxOk 3
      ⟨563, 564, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_21 :
    b4_00ababb_odBoxOk 3
      ⟨564, 565, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_22 :
    b4_00ababb_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_23 :
    b4_00ababb_odBoxOk 3
      ⟨566, 567, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_24 :
    b4_00ababb_odBoxOk 3
      ⟨567, 568, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_25 :
    b4_00ababb_odBoxOk 3
      ⟨568, 569, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_26 :
    b4_00ababb_odBoxOk 3
      ⟨569, 570, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_27 :
    b4_00ababb_odBoxOk 3
      ⟨570, 571, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_28 :
    b4_00ababb_odBoxOk 3
      ⟨571, 572, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_29 :
    b4_00ababb_odBoxOk 3
      ⟨572, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_30 :
    b4_00ababb_odBoxOk 3
      ⟨573, 574, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_31 :
    b4_00ababb_odBoxOk 3
      ⟨574, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_32 :
    b4_00ababb_odBoxOk 3
      ⟨575, 577, 128, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_33 :
    b4_00ababb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_34 :
    b4_00ababb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_35 :
    b4_00ababb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_36 :
    b4_00ababb_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_37 :
    b4_00ababb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_38 :
    b4_00ababb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_39 :
    b4_00ababb_odBoxOk 3
      ⟨583, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_40 :
    b4_00ababb_odBoxOk 3
      ⟨585, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_41 :
    b4_00ababb_odBoxOk 3
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_42 :
    b4_00ababb_odBoxOk 3
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_43 :
    b4_00ababb_odBoxOk 3
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_44 :
    b4_00ababb_odBoxOk 3
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_45 :
    b4_00ababb_odBoxOk 3
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_46 :
    b4_00ababb_odBoxOk 3
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_47 :
    b4_00ababb_odBoxOk 3
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_48 :
    b4_00ababb_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_49 :
    b4_00ababb_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_50 :
    b4_00ababb_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_51 :
    b4_00ababb_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_52 :
    b4_00ababb_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_53 :
    b4_00ababb_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_54 :
    b4_00ababb_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_55 :
    b4_00ababb_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_56 :
    b4_00ababb_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_57 :
    b4_00ababb_odBoxOk 3
      ⟨619, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_58 :
    b4_00ababb_odBoxOk 3
      ⟨623, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_59 :
    b4_00ababb_odBoxOk 3
      ⟨627, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_60 :
    b4_00ababb_odBoxOk 3
      ⟨631, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_61 :
    b4_00ababb_odBoxOk 3
      ⟨635, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_62 :
    b4_00ababb_odBoxOk 3
      ⟨639, 643, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_63 :
    b4_00ababb_odBoxOk 3
      ⟨643, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_64 :
    b4_00ababb_odBoxOk 3
      ⟨647, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_65 :
    b4_00ababb_odBoxOk 3
      ⟨651, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_66 :
    b4_00ababb_odBoxOk 3
      ⟨655, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_67 :
    b4_00ababb_odBoxOk 3
      ⟨659, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_68 :
    b4_00ababb_odBoxOk 3
      ⟨663, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_69 :
    b4_00ababb_odBoxOk 3
      ⟨667, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_70 :
    b4_00ababb_odBoxOk 3
      ⟨671, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_71 :
    b4_00ababb_odBoxOk 3
      ⟨675, 679, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_72 :
    b4_00ababb_odBoxOk 3
      ⟨679, 683, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_73 :
    b4_00ababb_odBoxOk 3
      ⟨683, 687, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_74 :
    b4_00ababb_odBoxOk 3
      ⟨687, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_75 :
    b4_00ababb_odBoxOk 3
      ⟨691, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_76 :
    b4_00ababb_odBoxOk 3
      ⟨695, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_77 :
    b4_00ababb_odBoxOk 3
      ⟨703, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_78 :
    b4_00ababb_odBoxOk 3
      ⟨711, 719, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_79 :
    b4_00ababb_odBoxOk 3
      ⟨719, 727, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_80 :
    b4_00ababb_odBoxOk 3
      ⟨727, 735, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_81 :
    b4_00ababb_odBoxOk 3
      ⟨735, 743, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_82 :
    b4_00ababb_odBoxOk 3
      ⟨743, 751, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_83 :
    b4_00ababb_odBoxOk 3
      ⟨751, 759, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_84 :
    b4_00ababb_odBoxOk 3
      ⟨759, 767, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_85 :
    b4_00ababb_odBoxOk 3
      ⟨767, 775, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_86 :
    b4_00ababb_odBoxOk 3
      ⟨775, 783, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_87 :
    b4_00ababb_odBoxOk 3
      ⟨783, 791, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_88 :
    b4_00ababb_odBoxOk 3
      ⟨791, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_89 :
    b4_00ababb_odBoxOk 3
      ⟨807, 823, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_90 :
    b4_00ababb_odBoxOk 3
      ⟨823, 839, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_91 :
    b4_00ababb_odBoxOk 3
      ⟨839, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_92 :
    b4_00ababb_odBoxOk 3
      ⟨855, 871, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_93 :
    b4_00ababb_odBoxOk 3
      ⟨871, 887, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_94 :
    b4_00ababb_odBoxOk 3
      ⟨887, 903, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_95 :
    b4_00ababb_odBoxOk 3
      ⟨903, 919, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_96 :
    b4_00ababb_odBoxOk 3
      ⟨919, 935, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_97 :
    b4_00ababb_odBoxOk 3
      ⟨935, 951, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_98 :
    b4_00ababb_odBoxOk 3
      ⟨951, 967, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_99 :
    b4_00ababb_odBoxOk 3
      ⟨967, 983, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_100 :
    b4_00ababb_odBoxOk 3
      ⟨983, 999, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_101 :
    b4_00ababb_odBoxOk 3
      ⟨999, 1015, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_102 :
    b4_00ababb_odBoxOk 3
      ⟨1015, 1031, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_103 :
    b4_00ababb_odBoxOk 3
      ⟨1031, 1047, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_104 :
    b4_00ababb_odBoxOk 3
      ⟨1047, 1079, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_105 :
    b4_00ababb_odBoxOk 3
      ⟨1079, 1111, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_106 :
    b4_00ababb_odBoxOk 3
      ⟨1111, 1143, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_107 :
    b4_00ababb_odBoxOk 3
      ⟨1143, 1175, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_108 :
    b4_00ababb_odBoxOk 3
      ⟨1175, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_109 :
    b4_00ababb_odBoxOk 3
      ⟨1207, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_110 :
    b4_00ababb_odBoxOk 3
      ⟨1239, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_111 :
    b4_00ababb_odBoxOk 3
      ⟨1271, 1303, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_112 :
    b4_00ababb_odBoxOk 3
      ⟨1303, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_113 :
    b4_00ababb_odBoxOk 3
      ⟨1335, 1367, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_114 :
    b4_00ababb_odBoxOk 3
      ⟨1367, 1399, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_115 :
    b4_00ababb_odBoxOk 3
      ⟨1399, 1431, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_116 :
    b4_00ababb_odBoxOk 3
      ⟨1431, 1463, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_117 :
    b4_00ababb_odBoxOk 3
      ⟨1463, 1495, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_118 :
    b4_00ababb_odBoxOk 3
      ⟨1495, 1527, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_119 :
    b4_00ababb_odBoxOk 3
      ⟨1527, 1559, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_120 :
    b4_00ababb_odBoxOk 3
      ⟨1559, 1591, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_121 :
    b4_00ababb_odBoxOk 3
      ⟨1591, 1623, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_122 :
    b4_00ababb_odBoxOk 3
      ⟨1623, 1655, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_123 :
    b4_00ababb_odBoxOk 3
      ⟨1655, 1719, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_124 :
    b4_00ababb_odBoxOk 3
      ⟨1719, 1783, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_125 :
    b4_00ababb_odBoxOk 3
      ⟨1783, 1847, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_126 :
    b4_00ababb_odBoxOk 3
      ⟨1847, 1911, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_127 :
    b4_00ababb_odBoxOk 3
      ⟨1911, 1975, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_128 :
    b4_00ababb_odBoxOk 3
      ⟨1975, 2039, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_129 :
    b4_00ababb_odBoxOk 3
      ⟨2039, 2103, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_130 :
    b4_00ababb_odBoxOk 3
      ⟨2103, 2167, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_131 :
    b4_00ababb_odBoxOk 3
      ⟨2167, 2231, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_132 :
    b4_00ababb_odBoxOk 3
      ⟨2231, 2295, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_133 :
    b4_00ababb_odBoxOk 3
      ⟨2295, 2359, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_134 :
    b4_00ababb_odBoxOk 3
      ⟨2359, 2487, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_135 :
    b4_00ababb_odBoxOk 3
      ⟨2487, 2615, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_136 :
    b4_00ababb_odBoxOk 3
      ⟨2615, 2743, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_137 :
    b4_00ababb_odBoxOk 3
      ⟨2743, 2871, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_138 :
    b4_00ababb_odBoxOk 3
      ⟨2871, 2999, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_139 :
    b4_00ababb_odBoxOk 3
      ⟨2999, 3127, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_140 :
    b4_00ababb_odBoxOk 3
      ⟨3127, 3255, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_141 :
    b4_00ababb_odBoxOk 3
      ⟨3255, 3383, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_142 :
    b4_00ababb_odBoxOk 3
      ⟨3383, 3511, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_143 :
    b4_00ababb_odBoxOk 3
      ⟨3511, 3767, 128, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_144 :
    b4_00ababb_odBoxOk 3
      ⟨3767, 4023, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_145 :
    b4_00ababb_odBoxOk 3
      ⟨4023, 4279, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_146 :
    b4_00ababb_odBoxOk 3
      ⟨4279, 4535, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_147 :
    b4_00ababb_odBoxOk 3
      ⟨4535, 4791, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_148 :
    b4_00ababb_odBoxOk 3
      ⟨4791, 5047, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_149 :
    b4_00ababb_odBoxOk 3
      ⟨5047, 5303, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_150 :
    b4_00ababb_odBoxOk 3
      ⟨5303, 5559, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_151 :
    b4_00ababb_odBoxOk 3
      ⟨5559, 5815, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_152 :
    b4_00ababb_odBoxOk 3
      ⟨5815, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 3
      48 1
      631 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 3
      48 1
      4 1 (b4_00ababb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_59 <|
  hr
private theorem b4_00ababb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 3
      48 1
      1559 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 3
      48 1
      631 128 (b4_00ababb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_119 <|
  hr
private theorem b4_00ababb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 3
      48 1
      1559 128 b4_00ababb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od3_152 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00ababb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 3
      48 1
      4 1 b4_00ababb_od3_boxes = true :=
  b4_00ababb_od3_ok_s0 <|
  b4_00ababb_od3_ok_s1 <|
  b4_00ababb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
