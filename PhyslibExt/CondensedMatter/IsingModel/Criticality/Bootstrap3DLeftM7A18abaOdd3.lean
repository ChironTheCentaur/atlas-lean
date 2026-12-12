/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A18abaCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.2,1.20125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7a_18aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_18aba_od3_0 :
    m7a_18aba_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_1 :
    m7a_18aba_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_2 :
    m7a_18aba_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_3 :
    m7a_18aba_odBoxOk 3
      ⟨67, 68, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_4 :
    m7a_18aba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_5 :
    m7a_18aba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_6 :
    m7a_18aba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_7 :
    m7a_18aba_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_8 :
    m7a_18aba_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_9 :
    m7a_18aba_odBoxOk 3
      ⟨141, 142, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_10 :
    m7a_18aba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_11 :
    m7a_18aba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_12 :
    m7a_18aba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_13 :
    m7a_18aba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_14 :
    m7a_18aba_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_15 :
    m7a_18aba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_16 :
    m7a_18aba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_17 :
    m7a_18aba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_18 :
    m7a_18aba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_19 :
    m7a_18aba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_20 :
    m7a_18aba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_21 :
    m7a_18aba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_22 :
    m7a_18aba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_23 :
    m7a_18aba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_24 :
    m7a_18aba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_25 :
    m7a_18aba_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_26 :
    m7a_18aba_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_27 :
    m7a_18aba_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_28 :
    m7a_18aba_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_29 :
    m7a_18aba_odBoxOk 3
      ⟨591, 593, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_30 :
    m7a_18aba_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_31 :
    m7a_18aba_odBoxOk 3
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_32 :
    m7a_18aba_odBoxOk 3
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_33 :
    m7a_18aba_odBoxOk 3
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_34 :
    m7a_18aba_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_35 :
    m7a_18aba_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_36 :
    m7a_18aba_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_37 :
    m7a_18aba_odBoxOk 3
      ⟨607, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_38 :
    m7a_18aba_odBoxOk 3
      ⟨611, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_39 :
    m7a_18aba_odBoxOk 3
      ⟨615, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_40 :
    m7a_18aba_odBoxOk 3
      ⟨619, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_41 :
    m7a_18aba_odBoxOk 3
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_42 :
    m7a_18aba_odBoxOk 3
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_43 :
    m7a_18aba_odBoxOk 3
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_44 :
    m7a_18aba_odBoxOk 3
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_45 :
    m7a_18aba_odBoxOk 3
      ⟨639, 643, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_46 :
    m7a_18aba_odBoxOk 3
      ⟨643, 647, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_47 :
    m7a_18aba_odBoxOk 3
      ⟨647, 651, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_48 :
    m7a_18aba_odBoxOk 3
      ⟨651, 655, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_49 :
    m7a_18aba_odBoxOk 3
      ⟨655, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_50 :
    m7a_18aba_odBoxOk 3
      ⟨663, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_51 :
    m7a_18aba_odBoxOk 3
      ⟨671, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_52 :
    m7a_18aba_odBoxOk 3
      ⟨679, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_53 :
    m7a_18aba_odBoxOk 3
      ⟨687, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_54 :
    m7a_18aba_odBoxOk 3
      ⟨695, 703, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_55 :
    m7a_18aba_odBoxOk 3
      ⟨703, 711, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_56 :
    m7a_18aba_odBoxOk 3
      ⟨711, 719, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_57 :
    m7a_18aba_odBoxOk 3
      ⟨719, 727, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_58 :
    m7a_18aba_odBoxOk 3
      ⟨727, 735, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_59 :
    m7a_18aba_odBoxOk 3
      ⟨735, 743, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_60 :
    m7a_18aba_odBoxOk 3
      ⟨743, 751, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_61 :
    m7a_18aba_odBoxOk 3
      ⟨751, 759, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_62 :
    m7a_18aba_odBoxOk 3
      ⟨759, 767, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_63 :
    m7a_18aba_odBoxOk 3
      ⟨767, 775, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_64 :
    m7a_18aba_odBoxOk 3
      ⟨775, 783, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_65 :
    m7a_18aba_odBoxOk 3
      ⟨783, 791, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_66 :
    m7a_18aba_odBoxOk 3
      ⟨791, 799, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_67 :
    m7a_18aba_odBoxOk 3
      ⟨799, 807, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_68 :
    m7a_18aba_odBoxOk 3
      ⟨807, 815, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_69 :
    m7a_18aba_odBoxOk 3
      ⟨815, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_70 :
    m7a_18aba_odBoxOk 3
      ⟨823, 831, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_71 :
    m7a_18aba_odBoxOk 3
      ⟨831, 839, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_72 :
    m7a_18aba_odBoxOk 3
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_73 :
    m7a_18aba_odBoxOk 3
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_74 :
    m7a_18aba_odBoxOk 3
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_75 :
    m7a_18aba_odBoxOk 3
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_76 :
    m7a_18aba_odBoxOk 3
      ⟨871, 879, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_77 :
    m7a_18aba_odBoxOk 3
      ⟨879, 887, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_78 :
    m7a_18aba_odBoxOk 3
      ⟨887, 895, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_79 :
    m7a_18aba_odBoxOk 3
      ⟨895, 903, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_80 :
    m7a_18aba_odBoxOk 3
      ⟨903, 911, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_81 :
    m7a_18aba_odBoxOk 3
      ⟨911, 919, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_82 :
    m7a_18aba_odBoxOk 3
      ⟨919, 927, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_83 :
    m7a_18aba_odBoxOk 3
      ⟨927, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_84 :
    m7a_18aba_odBoxOk 3
      ⟨935, 943, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_85 :
    m7a_18aba_odBoxOk 3
      ⟨943, 951, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_86 :
    m7a_18aba_odBoxOk 3
      ⟨951, 959, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_87 :
    m7a_18aba_odBoxOk 3
      ⟨959, 967, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_88 :
    m7a_18aba_odBoxOk 3
      ⟨967, 975, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_89 :
    m7a_18aba_odBoxOk 3
      ⟨975, 983, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_90 :
    m7a_18aba_odBoxOk 3
      ⟨983, 991, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_91 :
    m7a_18aba_odBoxOk 3
      ⟨991, 999, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_92 :
    m7a_18aba_odBoxOk 3
      ⟨999, 1007, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_93 :
    m7a_18aba_odBoxOk 3
      ⟨1007, 1015, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_94 :
    m7a_18aba_odBoxOk 3
      ⟨1015, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_95 :
    m7a_18aba_odBoxOk 3
      ⟨1023, 1031, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_96 :
    m7a_18aba_odBoxOk 3
      ⟨1031, 1039, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_97 :
    m7a_18aba_odBoxOk 3
      ⟨1039, 1047, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_98 :
    m7a_18aba_odBoxOk 3
      ⟨1047, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_99 :
    m7a_18aba_odBoxOk 3
      ⟨1055, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_100 :
    m7a_18aba_odBoxOk 3
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_101 :
    m7a_18aba_odBoxOk 3
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_102 :
    m7a_18aba_odBoxOk 3
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_103 :
    m7a_18aba_odBoxOk 3
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_104 :
    m7a_18aba_odBoxOk 3
      ⟨1095, 1103, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_105 :
    m7a_18aba_odBoxOk 3
      ⟨1103, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_106 :
    m7a_18aba_odBoxOk 3
      ⟨1111, 1127, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_107 :
    m7a_18aba_odBoxOk 3
      ⟨1127, 1143, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_108 :
    m7a_18aba_odBoxOk 3
      ⟨1143, 1159, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_109 :
    m7a_18aba_odBoxOk 3
      ⟨1159, 1175, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_110 :
    m7a_18aba_odBoxOk 3
      ⟨1175, 1191, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_111 :
    m7a_18aba_odBoxOk 3
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_112 :
    m7a_18aba_odBoxOk 3
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_113 :
    m7a_18aba_odBoxOk 3
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_114 :
    m7a_18aba_odBoxOk 3
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_115 :
    m7a_18aba_odBoxOk 3
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_116 :
    m7a_18aba_odBoxOk 3
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_117 :
    m7a_18aba_odBoxOk 3
      ⟨1287, 1303, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_118 :
    m7a_18aba_odBoxOk 3
      ⟨1303, 1319, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_119 :
    m7a_18aba_odBoxOk 3
      ⟨1319, 1335, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_120 :
    m7a_18aba_odBoxOk 3
      ⟨1335, 1367, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_121 :
    m7a_18aba_odBoxOk 3
      ⟨1367, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_122 :
    m7a_18aba_odBoxOk 3
      ⟨1399, 1431, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_123 :
    m7a_18aba_odBoxOk 3
      ⟨1431, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_124 :
    m7a_18aba_odBoxOk 3
      ⟨1463, 1495, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_125 :
    m7a_18aba_odBoxOk 3
      ⟨1495, 1527, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_126 :
    m7a_18aba_odBoxOk 3
      ⟨1527, 1559, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_127 :
    m7a_18aba_odBoxOk 3
      ⟨1559, 1591, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_128 :
    m7a_18aba_odBoxOk 3
      ⟨1591, 1623, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_129 :
    m7a_18aba_odBoxOk 3
      ⟨1623, 1655, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_130 :
    m7a_18aba_odBoxOk 3
      ⟨1655, 1687, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_131 :
    m7a_18aba_odBoxOk 3
      ⟨1687, 1719, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_132 :
    m7a_18aba_odBoxOk 3
      ⟨1719, 1783, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_133 :
    m7a_18aba_odBoxOk 3
      ⟨1783, 1847, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_134 :
    m7a_18aba_odBoxOk 3
      ⟨1847, 1911, 128, 34, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_135 :
    m7a_18aba_odBoxOk 3
      ⟨1911, 1975, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_136 :
    m7a_18aba_odBoxOk 3
      ⟨1975, 2039, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_137 :
    m7a_18aba_odBoxOk 3
      ⟨2039, 2103, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_138 :
    m7a_18aba_odBoxOk 3
      ⟨2103, 2167, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_139 :
    m7a_18aba_odBoxOk 3
      ⟨2167, 2231, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_140 :
    m7a_18aba_odBoxOk 3
      ⟨2231, 2295, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_141 :
    m7a_18aba_odBoxOk 3
      ⟨2295, 2359, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_142 :
    m7a_18aba_odBoxOk 3
      ⟨2359, 2423, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_143 :
    m7a_18aba_odBoxOk 3
      ⟨2423, 2487, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_144 :
    m7a_18aba_odBoxOk 3
      ⟨2487, 2551, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_145 :
    m7a_18aba_odBoxOk 3
      ⟨2551, 2679, 128, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_146 :
    m7a_18aba_odBoxOk 3
      ⟨2679, 2807, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_147 :
    m7a_18aba_odBoxOk 3
      ⟨2807, 2935, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_148 :
    m7a_18aba_odBoxOk 3
      ⟨2935, 3063, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_149 :
    m7a_18aba_odBoxOk 3
      ⟨3063, 3191, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_150 :
    m7a_18aba_odBoxOk 3
      ⟨3191, 3319, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_151 :
    m7a_18aba_odBoxOk 3
      ⟨3319, 3447, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_152 :
    m7a_18aba_odBoxOk 3
      ⟨3447, 3575, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_153 :
    m7a_18aba_odBoxOk 3
      ⟨3575, 3703, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_154 :
    m7a_18aba_odBoxOk 3
      ⟨3703, 3831, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_155 :
    m7a_18aba_odBoxOk 3
      ⟨3831, 3959, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_156 :
    m7a_18aba_odBoxOk 3
      ⟨3959, 4087, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_157 :
    m7a_18aba_odBoxOk 3
      ⟨4087, 4343, 128, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_158 :
    m7a_18aba_odBoxOk 3
      ⟨4343, 4599, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_159 :
    m7a_18aba_odBoxOk 3
      ⟨4599, 4855, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_160 :
    m7a_18aba_odBoxOk 3
      ⟨4855, 5111, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_161 :
    m7a_18aba_odBoxOk 3
      ⟨5111, 5367, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_162 :
    m7a_18aba_odBoxOk 3
      ⟨5367, 5623, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_163 :
    m7a_18aba_odBoxOk 3
      ⟨5623, 5879, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_164 :
    m7a_18aba_odBoxOk 3
      ⟨5879, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_pPos m7a_18aba_pNeg m7a_18aba_pPosCol m7a_18aba_pNegCol
      2057 2060 4800 4805 4000 3
      48 1
      743 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_pPos m7a_18aba_pNeg m7a_18aba_pPosCol m7a_18aba_pNegCol
      2057 2060 4800 4805 4000 3
      48 1
      4 1 (m7a_18aba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_59 <|
  hr
private theorem m7a_18aba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_pPos m7a_18aba_pNeg m7a_18aba_pPosCol m7a_18aba_pNegCol
      2057 2060 4800 4805 4000 3
      48 1
      1335 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_pPos m7a_18aba_pNeg m7a_18aba_pPosCol m7a_18aba_pNegCol
      2057 2060 4800 4805 4000 3
      48 1
      743 128 (m7a_18aba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_119 <|
  hr
private theorem m7a_18aba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_pPos m7a_18aba_pNeg m7a_18aba_pPosCol m7a_18aba_pNegCol
      2057 2060 4800 4805 4000 3
      48 1
      1335 128 m7a_18aba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_od3_164 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_18aba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_pPos m7a_18aba_pNeg m7a_18aba_pPosCol m7a_18aba_pNegCol
      2057 2060 4800 4805 4000 3
      48 1
      4 1 m7a_18aba_od3_boxes = true :=
  m7a_18aba_od3_ok_s0 <|
  m7a_18aba_od3_ok_s1 <|
  m7a_18aba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
