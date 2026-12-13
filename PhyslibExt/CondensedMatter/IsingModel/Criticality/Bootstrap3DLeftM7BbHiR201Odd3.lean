/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR201Core

/-!
# Mixed Odd Chunk 3 for `[0.5135,0.51425]x[1.37075,1.372]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7hr2_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2_01_od3_0 :
    m7hr2_01_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_1 :
    m7hr2_01_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_2 :
    m7hr2_01_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_3 :
    m7hr2_01_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_4 :
    m7hr2_01_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_5 :
    m7hr2_01_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_6 :
    m7hr2_01_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_7 :
    m7hr2_01_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_8 :
    m7hr2_01_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_9 :
    m7hr2_01_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_10 :
    m7hr2_01_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_11 :
    m7hr2_01_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_12 :
    m7hr2_01_odBoxOk 3
      ⟨140, 141, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_13 :
    m7hr2_01_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_14 :
    m7hr2_01_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_15 :
    m7hr2_01_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_16 :
    m7hr2_01_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_17 :
    m7hr2_01_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_18 :
    m7hr2_01_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_19 :
    m7hr2_01_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_20 :
    m7hr2_01_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_21 :
    m7hr2_01_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_22 :
    m7hr2_01_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_23 :
    m7hr2_01_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_24 :
    m7hr2_01_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_25 :
    m7hr2_01_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_26 :
    m7hr2_01_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_27 :
    m7hr2_01_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_28 :
    m7hr2_01_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_29 :
    m7hr2_01_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_30 :
    m7hr2_01_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_31 :
    m7hr2_01_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_32 :
    m7hr2_01_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_33 :
    m7hr2_01_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_34 :
    m7hr2_01_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_35 :
    m7hr2_01_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_36 :
    m7hr2_01_odBoxOk 3
      ⟨593, 595, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_37 :
    m7hr2_01_odBoxOk 3
      ⟨595, 597, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_38 :
    m7hr2_01_odBoxOk 3
      ⟨597, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_39 :
    m7hr2_01_odBoxOk 3
      ⟨599, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_40 :
    m7hr2_01_odBoxOk 3
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_41 :
    m7hr2_01_odBoxOk 3
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_42 :
    m7hr2_01_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_43 :
    m7hr2_01_odBoxOk 3
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_44 :
    m7hr2_01_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_45 :
    m7hr2_01_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_46 :
    m7hr2_01_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_47 :
    m7hr2_01_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_48 :
    m7hr2_01_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_49 :
    m7hr2_01_odBoxOk 3
      ⟨619, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_50 :
    m7hr2_01_odBoxOk 3
      ⟨623, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_51 :
    m7hr2_01_odBoxOk 3
      ⟨627, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_52 :
    m7hr2_01_odBoxOk 3
      ⟨631, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_53 :
    m7hr2_01_odBoxOk 3
      ⟨635, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_54 :
    m7hr2_01_odBoxOk 3
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_55 :
    m7hr2_01_odBoxOk 3
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_56 :
    m7hr2_01_odBoxOk 3
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_57 :
    m7hr2_01_odBoxOk 3
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_58 :
    m7hr2_01_odBoxOk 3
      ⟨655, 659, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_59 :
    m7hr2_01_odBoxOk 3
      ⟨659, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_60 :
    m7hr2_01_odBoxOk 3
      ⟨663, 671, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_61 :
    m7hr2_01_odBoxOk 3
      ⟨671, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_62 :
    m7hr2_01_odBoxOk 3
      ⟨679, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_63 :
    m7hr2_01_odBoxOk 3
      ⟨687, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_64 :
    m7hr2_01_odBoxOk 3
      ⟨695, 703, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_65 :
    m7hr2_01_odBoxOk 3
      ⟨703, 711, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_66 :
    m7hr2_01_odBoxOk 3
      ⟨711, 719, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_67 :
    m7hr2_01_odBoxOk 3
      ⟨719, 727, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_68 :
    m7hr2_01_odBoxOk 3
      ⟨727, 735, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_69 :
    m7hr2_01_odBoxOk 3
      ⟨735, 743, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_70 :
    m7hr2_01_odBoxOk 3
      ⟨743, 759, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_71 :
    m7hr2_01_odBoxOk 3
      ⟨759, 775, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_72 :
    m7hr2_01_odBoxOk 3
      ⟨775, 791, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_73 :
    m7hr2_01_odBoxOk 3
      ⟨791, 807, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_74 :
    m7hr2_01_odBoxOk 3
      ⟨807, 823, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_75 :
    m7hr2_01_odBoxOk 3
      ⟨823, 839, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_76 :
    m7hr2_01_odBoxOk 3
      ⟨839, 855, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_77 :
    m7hr2_01_odBoxOk 3
      ⟨855, 871, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_78 :
    m7hr2_01_odBoxOk 3
      ⟨871, 887, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_79 :
    m7hr2_01_odBoxOk 3
      ⟨887, 919, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_80 :
    m7hr2_01_odBoxOk 3
      ⟨919, 951, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_81 :
    m7hr2_01_odBoxOk 3
      ⟨951, 983, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_82 :
    m7hr2_01_odBoxOk 3
      ⟨983, 1015, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_83 :
    m7hr2_01_odBoxOk 3
      ⟨1015, 1047, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_84 :
    m7hr2_01_odBoxOk 3
      ⟨1047, 1079, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_85 :
    m7hr2_01_odBoxOk 3
      ⟨1079, 1111, 128, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_86 :
    m7hr2_01_odBoxOk 3
      ⟨1111, 1143, 128, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_87 :
    m7hr2_01_odBoxOk 3
      ⟨1143, 1175, 128, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_88 :
    m7hr2_01_odBoxOk 3
      ⟨1175, 1207, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_89 :
    m7hr2_01_odBoxOk 3
      ⟨1207, 1271, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_90 :
    m7hr2_01_odBoxOk 3
      ⟨1271, 1335, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_91 :
    m7hr2_01_odBoxOk 3
      ⟨1335, 1399, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_92 :
    m7hr2_01_odBoxOk 3
      ⟨1399, 1463, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_93 :
    m7hr2_01_odBoxOk 3
      ⟨1463, 1527, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_94 :
    m7hr2_01_odBoxOk 3
      ⟨1527, 1591, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_95 :
    m7hr2_01_odBoxOk 3
      ⟨1591, 1655, 128, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_96 :
    m7hr2_01_odBoxOk 3
      ⟨1655, 1719, 128, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_97 :
    m7hr2_01_odBoxOk 3
      ⟨1719, 1783, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_98 :
    m7hr2_01_odBoxOk 3
      ⟨1783, 1847, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_99 :
    m7hr2_01_odBoxOk 3
      ⟨1847, 1975, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_100 :
    m7hr2_01_odBoxOk 3
      ⟨1975, 2103, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_101 :
    m7hr2_01_odBoxOk 3
      ⟨2103, 2231, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_102 :
    m7hr2_01_odBoxOk 3
      ⟨2231, 2359, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_103 :
    m7hr2_01_odBoxOk 3
      ⟨2359, 2487, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_104 :
    m7hr2_01_odBoxOk 3
      ⟨2487, 2615, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_105 :
    m7hr2_01_odBoxOk 3
      ⟨2615, 2743, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_106 :
    m7hr2_01_odBoxOk 3
      ⟨2743, 2871, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_107 :
    m7hr2_01_odBoxOk 3
      ⟨2871, 2999, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_108 :
    m7hr2_01_odBoxOk 3
      ⟨2999, 3127, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_109 :
    m7hr2_01_odBoxOk 3
      ⟨3127, 3255, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_110 :
    m7hr2_01_odBoxOk 3
      ⟨3255, 3511, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_111 :
    m7hr2_01_odBoxOk 3
      ⟨3511, 3767, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_112 :
    m7hr2_01_odBoxOk 3
      ⟨3767, 4023, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_113 :
    m7hr2_01_odBoxOk 3
      ⟨4023, 4279, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_114 :
    m7hr2_01_odBoxOk 3
      ⟨4279, 4535, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_115 :
    m7hr2_01_odBoxOk 3
      ⟨4535, 4791, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_116 :
    m7hr2_01_odBoxOk 3
      ⟨4791, 5047, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_117 :
    m7hr2_01_odBoxOk 3
      ⟨5047, 5303, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_118 :
    m7hr2_01_odBoxOk 3
      ⟨5303, 5559, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_119 :
    m7hr2_01_odBoxOk 3
      ⟨5559, 5815, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_120 :
    m7hr2_01_odBoxOk 3
      ⟨5815, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_01_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 3
      48 1
      663 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 3
      48 1
      4 1 (m7hr2_01_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_59 <|
  hr
private theorem m7hr2_01_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 3
      48 1
      5815 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 3
      48 1
      663 128 (m7hr2_01_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_119 <|
  hr
private theorem m7hr2_01_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 3
      48 1
      5815 128 m7hr2_01_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_01_od3_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2_01_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_01_pPos m7hr2_01_pNeg m7hr2_01_pPosCol m7hr2_01_pNegCol
      2054 2057 5483 5488 4000 3
      48 1
      4 1 m7hr2_01_od3_boxes = true :=
  m7hr2_01_od3_ok_s0 <|
  m7hr2_01_od3_ok_s1 <|
  m7hr2_01_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
