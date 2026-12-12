/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A30bCore

/-!
# Mixed Odd Chunk 3 for `[0.516,0.517]x[1.2725,1.275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8a_30b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_30b_od3_0 :
    m8a_30b_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_1 :
    m8a_30b_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_2 :
    m8a_30b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_3 :
    m8a_30b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_4 :
    m8a_30b_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_5 :
    m8a_30b_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_6 :
    m8a_30b_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_7 :
    m8a_30b_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_8 :
    m8a_30b_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_9 :
    m8a_30b_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_10 :
    m8a_30b_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_11 :
    m8a_30b_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_12 :
    m8a_30b_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_13 :
    m8a_30b_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_14 :
    m8a_30b_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_15 :
    m8a_30b_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_16 :
    m8a_30b_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_17 :
    m8a_30b_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_18 :
    m8a_30b_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_19 :
    m8a_30b_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_20 :
    m8a_30b_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_21 :
    m8a_30b_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_22 :
    m8a_30b_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_23 :
    m8a_30b_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_24 :
    m8a_30b_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_25 :
    m8a_30b_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_26 :
    m8a_30b_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_27 :
    m8a_30b_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_28 :
    m8a_30b_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_29 :
    m8a_30b_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_30 :
    m8a_30b_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_31 :
    m8a_30b_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_32 :
    m8a_30b_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_33 :
    m8a_30b_odBoxOk 3
      ⟨297, 298, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_34 :
    m8a_30b_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_35 :
    m8a_30b_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_36 :
    m8a_30b_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_37 :
    m8a_30b_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_38 :
    m8a_30b_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_39 :
    m8a_30b_odBoxOk 3
      ⟨303, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_40 :
    m8a_30b_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_41 :
    m8a_30b_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_42 :
    m8a_30b_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_43 :
    m8a_30b_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_44 :
    m8a_30b_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_45 :
    m8a_30b_odBoxOk 3
      ⟨315, 317, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_46 :
    m8a_30b_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_47 :
    m8a_30b_odBoxOk 3
      ⟨319, 323, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_48 :
    m8a_30b_odBoxOk 3
      ⟨323, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_49 :
    m8a_30b_odBoxOk 3
      ⟨327, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_50 :
    m8a_30b_odBoxOk 3
      ⟨331, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_51 :
    m8a_30b_odBoxOk 3
      ⟨335, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_52 :
    m8a_30b_odBoxOk 3
      ⟨339, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_53 :
    m8a_30b_odBoxOk 3
      ⟨343, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_54 :
    m8a_30b_odBoxOk 3
      ⟨347, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_55 :
    m8a_30b_odBoxOk 3
      ⟨351, 355, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_56 :
    m8a_30b_odBoxOk 3
      ⟨355, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_57 :
    m8a_30b_odBoxOk 3
      ⟨359, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_58 :
    m8a_30b_odBoxOk 3
      ⟨363, 367, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_59 :
    m8a_30b_odBoxOk 3
      ⟨367, 371, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_60 :
    m8a_30b_odBoxOk 3
      ⟨371, 375, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_61 :
    m8a_30b_odBoxOk 3
      ⟨375, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_62 :
    m8a_30b_odBoxOk 3
      ⟨383, 391, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_63 :
    m8a_30b_odBoxOk 3
      ⟨391, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_64 :
    m8a_30b_odBoxOk 3
      ⟨399, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_65 :
    m8a_30b_odBoxOk 3
      ⟨407, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_66 :
    m8a_30b_odBoxOk 3
      ⟨415, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_67 :
    m8a_30b_odBoxOk 3
      ⟨423, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_68 :
    m8a_30b_odBoxOk 3
      ⟨431, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_69 :
    m8a_30b_odBoxOk 3
      ⟨439, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_70 :
    m8a_30b_odBoxOk 3
      ⟨447, 455, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_71 :
    m8a_30b_odBoxOk 3
      ⟨455, 463, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_72 :
    m8a_30b_odBoxOk 3
      ⟨463, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_73 :
    m8a_30b_odBoxOk 3
      ⟨471, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_74 :
    m8a_30b_odBoxOk 3
      ⟨479, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_75 :
    m8a_30b_odBoxOk 3
      ⟨487, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_76 :
    m8a_30b_odBoxOk 3
      ⟨495, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_77 :
    m8a_30b_odBoxOk 3
      ⟨503, 507, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_78 :
    m8a_30b_odBoxOk 3
      ⟨507, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_79 :
    m8a_30b_odBoxOk 3
      ⟨511, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_80 :
    m8a_30b_odBoxOk 3
      ⟨515, 519, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_81 :
    m8a_30b_odBoxOk 3
      ⟨519, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_82 :
    m8a_30b_odBoxOk 3
      ⟨523, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_83 :
    m8a_30b_odBoxOk 3
      ⟨527, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_84 :
    m8a_30b_odBoxOk 3
      ⟨531, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_85 :
    m8a_30b_odBoxOk 3
      ⟨535, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_86 :
    m8a_30b_odBoxOk 3
      ⟨539, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_87 :
    m8a_30b_odBoxOk 3
      ⟨543, 551, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_88 :
    m8a_30b_odBoxOk 3
      ⟨551, 559, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_89 :
    m8a_30b_odBoxOk 3
      ⟨559, 567, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_90 :
    m8a_30b_odBoxOk 3
      ⟨567, 575, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_91 :
    m8a_30b_odBoxOk 3
      ⟨575, 583, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_92 :
    m8a_30b_odBoxOk 3
      ⟨583, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_93 :
    m8a_30b_odBoxOk 3
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_94 :
    m8a_30b_odBoxOk 3
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_95 :
    m8a_30b_odBoxOk 3
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_96 :
    m8a_30b_odBoxOk 3
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_97 :
    m8a_30b_odBoxOk 3
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_98 :
    m8a_30b_odBoxOk 3
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_99 :
    m8a_30b_odBoxOk 3
      ⟨639, 647, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_100 :
    m8a_30b_odBoxOk 3
      ⟨647, 655, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_101 :
    m8a_30b_odBoxOk 3
      ⟨655, 663, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_102 :
    m8a_30b_odBoxOk 3
      ⟨663, 671, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_103 :
    m8a_30b_odBoxOk 3
      ⟨671, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_104 :
    m8a_30b_odBoxOk 3
      ⟨687, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_105 :
    m8a_30b_odBoxOk 3
      ⟨703, 719, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_106 :
    m8a_30b_odBoxOk 3
      ⟨719, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_107 :
    m8a_30b_odBoxOk 3
      ⟨735, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_108 :
    m8a_30b_odBoxOk 3
      ⟨751, 767, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_109 :
    m8a_30b_odBoxOk 3
      ⟨767, 783, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_110 :
    m8a_30b_odBoxOk 3
      ⟨783, 799, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_111 :
    m8a_30b_odBoxOk 3
      ⟨799, 815, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_112 :
    m8a_30b_odBoxOk 3
      ⟨815, 831, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_113 :
    m8a_30b_odBoxOk 3
      ⟨831, 847, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_114 :
    m8a_30b_odBoxOk 3
      ⟨847, 863, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_115 :
    m8a_30b_odBoxOk 3
      ⟨863, 879, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_116 :
    m8a_30b_odBoxOk 3
      ⟨879, 911, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_117 :
    m8a_30b_odBoxOk 3
      ⟨911, 943, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_118 :
    m8a_30b_odBoxOk 3
      ⟨943, 975, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_119 :
    m8a_30b_odBoxOk 3
      ⟨975, 1007, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_120 :
    m8a_30b_odBoxOk 3
      ⟨1007, 1039, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_121 :
    m8a_30b_odBoxOk 3
      ⟨1039, 1071, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_122 :
    m8a_30b_odBoxOk 3
      ⟨1071, 1103, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_123 :
    m8a_30b_odBoxOk 3
      ⟨1103, 1135, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_124 :
    m8a_30b_odBoxOk 3
      ⟨1135, 1167, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_125 :
    m8a_30b_odBoxOk 3
      ⟨1167, 1199, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_126 :
    m8a_30b_odBoxOk 3
      ⟨1199, 1231, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_127 :
    m8a_30b_odBoxOk 3
      ⟨1231, 1263, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_128 :
    m8a_30b_odBoxOk 3
      ⟨1263, 1295, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_129 :
    m8a_30b_odBoxOk 3
      ⟨1295, 1327, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_130 :
    m8a_30b_odBoxOk 3
      ⟨1327, 1391, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_131 :
    m8a_30b_odBoxOk 3
      ⟨1391, 1455, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_132 :
    m8a_30b_odBoxOk 3
      ⟨1455, 1519, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_133 :
    m8a_30b_odBoxOk 3
      ⟨1519, 1583, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_134 :
    m8a_30b_odBoxOk 3
      ⟨1583, 1647, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_135 :
    m8a_30b_odBoxOk 3
      ⟨1647, 1711, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_136 :
    m8a_30b_odBoxOk 3
      ⟨1711, 1775, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_137 :
    m8a_30b_odBoxOk 3
      ⟨1775, 1839, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_138 :
    m8a_30b_odBoxOk 3
      ⟨1839, 1903, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_139 :
    m8a_30b_odBoxOk 3
      ⟨1903, 1967, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_140 :
    m8a_30b_odBoxOk 3
      ⟨1967, 2031, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_141 :
    m8a_30b_odBoxOk 3
      ⟨2031, 2095, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_142 :
    m8a_30b_odBoxOk 3
      ⟨2095, 2159, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_143 :
    m8a_30b_odBoxOk 3
      ⟨2159, 2223, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_144 :
    m8a_30b_odBoxOk 3
      ⟨2223, 2351, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_145 :
    m8a_30b_odBoxOk 3
      ⟨2351, 2479, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_146 :
    m8a_30b_odBoxOk 3
      ⟨2479, 2607, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_147 :
    m8a_30b_odBoxOk 3
      ⟨2607, 2735, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_148 :
    m8a_30b_odBoxOk 3
      ⟨2735, 2863, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_149 :
    m8a_30b_odBoxOk 3
      ⟨5726, 5935, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_150 :
    m8a_30b_odBoxOk 3
      ⟨5935, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 3
      48 1
      371 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 3
      48 1
      4 1 (m8a_30b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_59 <|
  hr
private theorem m8a_30b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 3
      48 1
      1007 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 3
      48 1
      371 64 (m8a_30b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_119 <|
  hr
private theorem m8a_30b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 3
      48 1
      1007 64 m8a_30b_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30b_od3_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_30b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 3
      48 1
      4 1 m8a_30b_od3_boxes = true :=
  m8a_30b_od3_ok_s0 <|
  m8a_30b_od3_ok_s1 <|
  m8a_30b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
