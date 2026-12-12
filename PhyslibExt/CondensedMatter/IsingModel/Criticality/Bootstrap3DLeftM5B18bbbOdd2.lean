/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18bbbCore

/-!
# Mixed Odd Chunk 2 for `[0.51125,0.512]x[1.24375,1.245]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m5b_18bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18bbb_od2_0 :
    m5b_18bbb_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_1 :
    m5b_18bbb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_2 :
    m5b_18bbb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_3 :
    m5b_18bbb_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_4 :
    m5b_18bbb_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_5 :
    m5b_18bbb_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_6 :
    m5b_18bbb_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_7 :
    m5b_18bbb_odBoxOk 2
      ⟨112, 113, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_8 :
    m5b_18bbb_odBoxOk 2
      ⟨113, 114, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_9 :
    m5b_18bbb_odBoxOk 2
      ⟨57, 58, 16, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_10 :
    m5b_18bbb_odBoxOk 2
      ⟨58, 59, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_11 :
    m5b_18bbb_odBoxOk 2
      ⟨59, 60, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_12 :
    m5b_18bbb_odBoxOk 2
      ⟨60, 61, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_13 :
    m5b_18bbb_odBoxOk 2
      ⟨61, 62, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_14 :
    m5b_18bbb_odBoxOk 2
      ⟨62, 63, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_15 :
    m5b_18bbb_odBoxOk 2
      ⟨63, 64, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_16 :
    m5b_18bbb_odBoxOk 2
      ⟨64, 65, 16, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_17 :
    m5b_18bbb_odBoxOk 2
      ⟨130, 131, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_18 :
    m5b_18bbb_odBoxOk 2
      ⟨131, 132, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_19 :
    m5b_18bbb_odBoxOk 2
      ⟨132, 133, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_20 :
    m5b_18bbb_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_21 :
    m5b_18bbb_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_22 :
    m5b_18bbb_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_23 :
    m5b_18bbb_odBoxOk 2
      ⟨136, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_24 :
    m5b_18bbb_odBoxOk 2
      ⟨137, 138, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_25 :
    m5b_18bbb_odBoxOk 2
      ⟨138, 139, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_26 :
    m5b_18bbb_odBoxOk 2
      ⟨139, 140, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_27 :
    m5b_18bbb_odBoxOk 2
      ⟨140, 141, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_28 :
    m5b_18bbb_odBoxOk 2
      ⟨282, 283, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_29 :
    m5b_18bbb_odBoxOk 2
      ⟨283, 284, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_30 :
    m5b_18bbb_odBoxOk 2
      ⟨284, 285, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_31 :
    m5b_18bbb_odBoxOk 2
      ⟨285, 286, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_32 :
    m5b_18bbb_odBoxOk 2
      ⟨286, 287, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_33 :
    m5b_18bbb_odBoxOk 2
      ⟨287, 288, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_34 :
    m5b_18bbb_odBoxOk 2
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_35 :
    m5b_18bbb_odBoxOk 2
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_36 :
    m5b_18bbb_odBoxOk 2
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_37 :
    m5b_18bbb_odBoxOk 2
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_38 :
    m5b_18bbb_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_39 :
    m5b_18bbb_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_40 :
    m5b_18bbb_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_41 :
    m5b_18bbb_odBoxOk 2
      ⟨295, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_42 :
    m5b_18bbb_odBoxOk 2
      ⟨297, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_43 :
    m5b_18bbb_odBoxOk 2
      ⟨299, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_44 :
    m5b_18bbb_odBoxOk 2
      ⟨301, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_45 :
    m5b_18bbb_odBoxOk 2
      ⟨303, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_46 :
    m5b_18bbb_odBoxOk 2
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_47 :
    m5b_18bbb_odBoxOk 2
      ⟨307, 309, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_48 :
    m5b_18bbb_odBoxOk 2
      ⟨309, 311, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_49 :
    m5b_18bbb_odBoxOk 2
      ⟨311, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_50 :
    m5b_18bbb_odBoxOk 2
      ⟨315, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_51 :
    m5b_18bbb_odBoxOk 2
      ⟨319, 323, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_52 :
    m5b_18bbb_odBoxOk 2
      ⟨323, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_53 :
    m5b_18bbb_odBoxOk 2
      ⟨327, 331, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_54 :
    m5b_18bbb_odBoxOk 2
      ⟨331, 335, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_55 :
    m5b_18bbb_odBoxOk 2
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_56 :
    m5b_18bbb_odBoxOk 2
      ⟨339, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_57 :
    m5b_18bbb_odBoxOk 2
      ⟨343, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_58 :
    m5b_18bbb_odBoxOk 2
      ⟨347, 351, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_59 :
    m5b_18bbb_odBoxOk 2
      ⟨351, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_60 :
    m5b_18bbb_odBoxOk 2
      ⟨359, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_61 :
    m5b_18bbb_odBoxOk 2
      ⟨367, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_62 :
    m5b_18bbb_odBoxOk 2
      ⟨375, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_63 :
    m5b_18bbb_odBoxOk 2
      ⟨383, 391, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_64 :
    m5b_18bbb_odBoxOk 2
      ⟨391, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_65 :
    m5b_18bbb_odBoxOk 2
      ⟨399, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_66 :
    m5b_18bbb_odBoxOk 2
      ⟨407, 415, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_67 :
    m5b_18bbb_odBoxOk 2
      ⟨415, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_68 :
    m5b_18bbb_odBoxOk 2
      ⟨423, 431, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_69 :
    m5b_18bbb_odBoxOk 2
      ⟨431, 439, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_70 :
    m5b_18bbb_odBoxOk 2
      ⟨439, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_71 :
    m5b_18bbb_odBoxOk 2
      ⟨447, 455, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_72 :
    m5b_18bbb_odBoxOk 2
      ⟨455, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_73 :
    m5b_18bbb_odBoxOk 2
      ⟨463, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_74 :
    m5b_18bbb_odBoxOk 2
      ⟨471, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_75 :
    m5b_18bbb_odBoxOk 2
      ⟨479, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_76 :
    m5b_18bbb_odBoxOk 2
      ⟨487, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_77 :
    m5b_18bbb_odBoxOk 2
      ⟨495, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_78 :
    m5b_18bbb_odBoxOk 2
      ⟨503, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_79 :
    m5b_18bbb_odBoxOk 2
      ⟨511, 519, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_80 :
    m5b_18bbb_odBoxOk 2
      ⟨519, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_81 :
    m5b_18bbb_odBoxOk 2
      ⟨527, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_82 :
    m5b_18bbb_odBoxOk 2
      ⟨535, 543, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_83 :
    m5b_18bbb_odBoxOk 2
      ⟨543, 551, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_84 :
    m5b_18bbb_odBoxOk 2
      ⟨551, 559, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_85 :
    m5b_18bbb_odBoxOk 2
      ⟨559, 567, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_86 :
    m5b_18bbb_odBoxOk 2
      ⟨567, 583, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_87 :
    m5b_18bbb_odBoxOk 2
      ⟨583, 599, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_88 :
    m5b_18bbb_odBoxOk 2
      ⟨599, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_89 :
    m5b_18bbb_odBoxOk 2
      ⟨615, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_90 :
    m5b_18bbb_odBoxOk 2
      ⟨631, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_91 :
    m5b_18bbb_odBoxOk 2
      ⟨647, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_92 :
    m5b_18bbb_odBoxOk 2
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_93 :
    m5b_18bbb_odBoxOk 2
      ⟨679, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_94 :
    m5b_18bbb_odBoxOk 2
      ⟨695, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_95 :
    m5b_18bbb_odBoxOk 2
      ⟨711, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_96 :
    m5b_18bbb_odBoxOk 2
      ⟨727, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_97 :
    m5b_18bbb_odBoxOk 2
      ⟨743, 759, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_98 :
    m5b_18bbb_odBoxOk 2
      ⟨759, 775, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_99 :
    m5b_18bbb_odBoxOk 2
      ⟨775, 791, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_100 :
    m5b_18bbb_odBoxOk 2
      ⟨791, 807, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_101 :
    m5b_18bbb_odBoxOk 2
      ⟨807, 823, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_102 :
    m5b_18bbb_odBoxOk 2
      ⟨823, 855, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_103 :
    m5b_18bbb_odBoxOk 2
      ⟨855, 887, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_104 :
    m5b_18bbb_odBoxOk 2
      ⟨887, 919, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_105 :
    m5b_18bbb_odBoxOk 2
      ⟨919, 951, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_106 :
    m5b_18bbb_odBoxOk 2
      ⟨951, 983, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_107 :
    m5b_18bbb_odBoxOk 2
      ⟨983, 1015, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_108 :
    m5b_18bbb_odBoxOk 2
      ⟨1015, 1047, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_109 :
    m5b_18bbb_odBoxOk 2
      ⟨1047, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_110 :
    m5b_18bbb_odBoxOk 2
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_111 :
    m5b_18bbb_odBoxOk 2
      ⟨1111, 1143, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_112 :
    m5b_18bbb_odBoxOk 2
      ⟨1143, 1207, 64, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_113 :
    m5b_18bbb_odBoxOk 2
      ⟨1207, 1271, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_114 :
    m5b_18bbb_odBoxOk 2
      ⟨1271, 1335, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_115 :
    m5b_18bbb_odBoxOk 2
      ⟨1335, 1399, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_116 :
    m5b_18bbb_odBoxOk 2
      ⟨1399, 1463, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_117 :
    m5b_18bbb_odBoxOk 2
      ⟨1463, 1527, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_118 :
    m5b_18bbb_odBoxOk 2
      ⟨1527, 1591, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_119 :
    m5b_18bbb_odBoxOk 2
      ⟨1591, 1655, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_120 :
    m5b_18bbb_odBoxOk 2
      ⟨1655, 1719, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_121 :
    m5b_18bbb_odBoxOk 2
      ⟨1719, 1847, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_122 :
    m5b_18bbb_odBoxOk 2
      ⟨1847, 1975, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_123 :
    m5b_18bbb_odBoxOk 2
      ⟨1975, 2103, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_124 :
    m5b_18bbb_odBoxOk 2
      ⟨2103, 2231, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_125 :
    m5b_18bbb_odBoxOk 2
      ⟨2231, 2359, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_126 :
    m5b_18bbb_odBoxOk 2
      ⟨2359, 2487, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_127 :
    m5b_18bbb_odBoxOk 2
      ⟨2487, 2615, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_128 :
    m5b_18bbb_odBoxOk 2
      ⟨2615, 2743, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_129 :
    m5b_18bbb_odBoxOk 2
      ⟨2743, 2871, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_130 :
    m5b_18bbb_odBoxOk 2
      ⟨2871, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bbb_pPos m5b_18bbb_pNeg m5b_18bbb_pPosCol m5b_18bbb_pNegCol
      2045 2048 4975 4980 4000 2
      48 1
      359 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bbb_pPos m5b_18bbb_pNeg m5b_18bbb_pPosCol m5b_18bbb_pNegCol
      2045 2048 4975 4980 4000 2
      48 1
      3 1 (m5b_18bbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_59 <|
  hr
private theorem m5b_18bbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bbb_pPos m5b_18bbb_pNeg m5b_18bbb_pPosCol m5b_18bbb_pNegCol
      2045 2048 4975 4980 4000 2
      48 1
      1655 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bbb_pPos m5b_18bbb_pNeg m5b_18bbb_pPosCol m5b_18bbb_pNegCol
      2045 2048 4975 4980 4000 2
      48 1
      359 64 (m5b_18bbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_119 <|
  hr
private theorem m5b_18bbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bbb_pPos m5b_18bbb_pNeg m5b_18bbb_pPosCol m5b_18bbb_pNegCol
      2045 2048 4975 4980 4000 2
      48 1
      1655 64 m5b_18bbb_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od2_130 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_18bbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bbb_pPos m5b_18bbb_pNeg m5b_18bbb_pPosCol m5b_18bbb_pNegCol
      2045 2048 4975 4980 4000 2
      48 1
      3 1 m5b_18bbb_od2_boxes = true :=
  m5b_18bbb_od2_ok_s0 <|
  m5b_18bbb_od2_ok_s1 <|
  m5b_18bbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
