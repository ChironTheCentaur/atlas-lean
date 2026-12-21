/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP130Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,4099/8000]x[2063/1600,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp130_od3_s0_0 :
    pcp130_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_1 :
    pcp130_odBoxOk 3
      ⟨65, 66, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_2 :
    pcp130_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_3 :
    pcp130_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_4 :
    pcp130_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_5 :
    pcp130_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_6 :
    pcp130_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_7 :
    pcp130_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_8 :
    pcp130_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_9 :
    pcp130_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_10 :
    pcp130_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_11 :
    pcp130_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_12 :
    pcp130_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_13 :
    pcp130_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_14 :
    pcp130_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_15 :
    pcp130_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_16 :
    pcp130_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_17 :
    pcp130_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_18 :
    pcp130_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_19 :
    pcp130_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_20 :
    pcp130_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_21 :
    pcp130_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_22 :
    pcp130_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_23 :
    pcp130_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_24 :
    pcp130_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_25 :
    pcp130_odBoxOk 3
      ⟨299, 300, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_26 :
    pcp130_odBoxOk 3
      ⟨300, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_27 :
    pcp130_odBoxOk 3
      ⟨301, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_28 :
    pcp130_odBoxOk 3
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_29 :
    pcp130_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_30 :
    pcp130_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_31 :
    pcp130_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_32 :
    pcp130_odBoxOk 3
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_33 :
    pcp130_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_34 :
    pcp130_odBoxOk 3
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_35 :
    pcp130_odBoxOk 3
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_36 :
    pcp130_odBoxOk 3
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_37 :
    pcp130_odBoxOk 3
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_38 :
    pcp130_odBoxOk 3
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_39 :
    pcp130_odBoxOk 3
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_40 :
    pcp130_odBoxOk 3
      ⟨327, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_41 :
    pcp130_odBoxOk 3
      ⟨329, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_42 :
    pcp130_odBoxOk 3
      ⟨331, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_43 :
    pcp130_odBoxOk 3
      ⟨333, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_44 :
    pcp130_odBoxOk 3
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_45 :
    pcp130_odBoxOk 3
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_46 :
    pcp130_odBoxOk 3
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_47 :
    pcp130_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_48 :
    pcp130_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_49 :
    pcp130_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_50 :
    pcp130_odBoxOk 3
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_51 :
    pcp130_odBoxOk 3
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_52 :
    pcp130_odBoxOk 3
      ⟨351, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_53 :
    pcp130_odBoxOk 3
      ⟨355, 359, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_54 :
    pcp130_odBoxOk 3
      ⟨359, 363, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_55 :
    pcp130_odBoxOk 3
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_56 :
    pcp130_odBoxOk 3
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_57 :
    pcp130_odBoxOk 3
      ⟨371, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_58 :
    pcp130_odBoxOk 3
      ⟨375, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_59 :
    pcp130_odBoxOk 3
      ⟨379, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_60 :
    pcp130_odBoxOk 3
      ⟨383, 387, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_61 :
    pcp130_odBoxOk 3
      ⟨387, 391, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_62 :
    pcp130_odBoxOk 3
      ⟨391, 395, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_63 :
    pcp130_odBoxOk 3
      ⟨395, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_64 :
    pcp130_odBoxOk 3
      ⟨399, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_65 :
    pcp130_odBoxOk 3
      ⟨403, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_66 :
    pcp130_odBoxOk 3
      ⟨407, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_67 :
    pcp130_odBoxOk 3
      ⟨411, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_68 :
    pcp130_odBoxOk 3
      ⟨415, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_69 :
    pcp130_odBoxOk 3
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_70 :
    pcp130_odBoxOk 3
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_71 :
    pcp130_odBoxOk 3
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_72 :
    pcp130_odBoxOk 3
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_73 :
    pcp130_odBoxOk 3
      ⟨435, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_74 :
    pcp130_odBoxOk 3
      ⟨439, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_75 :
    pcp130_odBoxOk 3
      ⟨443, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_76 :
    pcp130_odBoxOk 3
      ⟨447, 451, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_77 :
    pcp130_odBoxOk 3
      ⟨451, 455, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_78 :
    pcp130_odBoxOk 3
      ⟨455, 459, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_79 :
    pcp130_odBoxOk 3
      ⟨459, 463, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_80 :
    pcp130_odBoxOk 3
      ⟨463, 467, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_81 :
    pcp130_odBoxOk 3
      ⟨467, 471, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_82 :
    pcp130_odBoxOk 3
      ⟨471, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_83 :
    pcp130_odBoxOk 3
      ⟨475, 479, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_84 :
    pcp130_odBoxOk 3
      ⟨479, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_85 :
    pcp130_odBoxOk 3
      ⟨487, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_86 :
    pcp130_odBoxOk 3
      ⟨495, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_87 :
    pcp130_odBoxOk 3
      ⟨503, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_88 :
    pcp130_odBoxOk 3
      ⟨511, 519, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_89 :
    pcp130_odBoxOk 3
      ⟨519, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_90 :
    pcp130_odBoxOk 3
      ⟨527, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_91 :
    pcp130_odBoxOk 3
      ⟨535, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_92 :
    pcp130_odBoxOk 3
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_93 :
    pcp130_odBoxOk 3
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_94 :
    pcp130_odBoxOk 3
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_95 :
    pcp130_odBoxOk 3
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_96 :
    pcp130_odBoxOk 3
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_97 :
    pcp130_odBoxOk 3
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_98 :
    pcp130_odBoxOk 3
      ⟨591, 599, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_99 :
    pcp130_odBoxOk 3
      ⟨599, 615, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_100 :
    pcp130_odBoxOk 3
      ⟨615, 631, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_101 :
    pcp130_odBoxOk 3
      ⟨631, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_102 :
    pcp130_odBoxOk 3
      ⟨647, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_103 :
    pcp130_odBoxOk 3
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_104 :
    pcp130_odBoxOk 3
      ⟨679, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_105 :
    pcp130_odBoxOk 3
      ⟨695, 711, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_106 :
    pcp130_odBoxOk 3
      ⟨711, 727, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_107 :
    pcp130_odBoxOk 3
      ⟨727, 743, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_108 :
    pcp130_odBoxOk 3
      ⟨743, 759, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_109 :
    pcp130_odBoxOk 3
      ⟨759, 775, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_110 :
    pcp130_odBoxOk 3
      ⟨775, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_111 :
    pcp130_odBoxOk 3
      ⟨807, 839, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_112 :
    pcp130_odBoxOk 3
      ⟨839, 871, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_113 :
    pcp130_odBoxOk 3
      ⟨871, 903, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_114 :
    pcp130_odBoxOk 3
      ⟨903, 935, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_115 :
    pcp130_odBoxOk 3
      ⟨935, 967, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_116 :
    pcp130_odBoxOk 3
      ⟨967, 999, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_117 :
    pcp130_odBoxOk 3
      ⟨999, 1031, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_118 :
    pcp130_odBoxOk 3
      ⟨1031, 1063, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_119 :
    pcp130_odBoxOk 3
      ⟨1063, 1127, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_120 :
    pcp130_odBoxOk 3
      ⟨1127, 1191, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_121 :
    pcp130_odBoxOk 3
      ⟨1191, 1255, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_122 :
    pcp130_odBoxOk 3
      ⟨1255, 1319, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_123 :
    pcp130_odBoxOk 3
      ⟨1319, 1383, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_124 :
    pcp130_odBoxOk 3
      ⟨1383, 1447, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_125 :
    pcp130_odBoxOk 3
      ⟨1447, 1511, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_126 :
    pcp130_odBoxOk 3
      ⟨1511, 1575, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_127 :
    pcp130_odBoxOk 3
      ⟨1575, 1639, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_128 :
    pcp130_odBoxOk 3
      ⟨1639, 1767, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_129 :
    pcp130_odBoxOk 3
      ⟨1767, 1895, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_130 :
    pcp130_odBoxOk 3
      ⟨1895, 2023, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_131 :
    pcp130_odBoxOk 3
      ⟨2023, 2151, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_132 :
    pcp130_odBoxOk 3
      ⟨2151, 2279, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_133 :
    pcp130_odBoxOk 3
      ⟨2279, 2407, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_134 :
    pcp130_odBoxOk 3
      ⟨2407, 2535, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_135 :
    pcp130_odBoxOk 3
      ⟨2535, 2663, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_136 :
    pcp130_odBoxOk 3
      ⟨2663, 2791, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_137 :
    pcp130_odBoxOk 3
      ⟨2791, 3047, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od3_s0_138 :
    pcp130_odBoxOk 3
      ⟨3047, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp130_od3_s0_boxes_c0 : List OddFastBox :=
  [⟨64, 65, 16, 44, 12, 4, true⟩, ⟨65, 66, 16, 44, 14, 4, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 12, 1, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 13, 1, true⟩,
   ⟨139, 140, 32, 44, 13, 1, true⟩, ⟨140, 141, 32, 44, 14, 1, true⟩,
   ⟨141, 142, 32, 44, 14, 1, true⟩, ⟨142, 143, 32, 44, 14, 1, true⟩,
   ⟨143, 144, 32, 44, 14, 1, true⟩, ⟨288, 289, 64, 44, 12, 1, false⟩,
   ⟨289, 290, 64, 44, 12, 1, false⟩, ⟨290, 291, 64, 44, 12, 1, false⟩,
   ⟨291, 292, 64, 44, 12, 1, false⟩, ⟨292, 293, 64, 44, 12, 1, false⟩,
   ⟨293, 294, 64, 44, 12, 1, false⟩, ⟨294, 295, 64, 44, 12, 1, false⟩,
   ⟨295, 296, 64, 44, 12, 1, false⟩, ⟨296, 297, 64, 44, 12, 1, false⟩,
   ⟨297, 298, 64, 44, 12, 1, false⟩, ⟨298, 299, 64, 44, 12, 1, false⟩,
   ⟨299, 300, 64, 44, 11, 1, false⟩, ⟨300, 301, 64, 44, 11, 1, false⟩,
   ⟨301, 303, 64, 44, 14, 1, false⟩, ⟨303, 305, 64, 44, 13, 1, false⟩,
   ⟨305, 307, 64, 44, 12, 1, false⟩, ⟨307, 309, 64, 44, 12, 1, false⟩,
   ⟨309, 311, 64, 44, 12, 1, false⟩, ⟨311, 313, 64, 44, 12, 1, false⟩,
   ⟨313, 315, 64, 44, 11, 1, false⟩, ⟨315, 317, 64, 44, 11, 1, false⟩,
   ⟨317, 319, 64, 44, 11, 1, false⟩, ⟨319, 321, 64, 44, 11, 1, false⟩,
   ⟨321, 323, 64, 43, 11, 1, false⟩, ⟨323, 325, 64, 43, 11, 1, false⟩,
   ⟨325, 327, 64, 43, 11, 1, false⟩, ⟨327, 329, 64, 43, 10, 1, false⟩,
   ⟨329, 331, 64, 43, 10, 1, false⟩, ⟨331, 333, 64, 43, 10, 1, false⟩,
   ⟨333, 335, 64, 43, 10, 1, false⟩, ⟨335, 337, 64, 43, 10, 1, false⟩,
   ⟨337, 339, 64, 43, 10, 1, false⟩, ⟨339, 341, 64, 43, 10, 1, false⟩,
   ⟨341, 343, 64, 43, 10, 1, false⟩, ⟨343, 345, 64, 43, 10, 1, false⟩,
   ⟨345, 347, 64, 43, 10, 1, false⟩, ⟨347, 349, 64, 43, 10, 1, false⟩,
   ⟨349, 351, 64, 43, 10, 1, false⟩, ⟨351, 355, 64, 43, 12, 1, false⟩,
   ⟨355, 359, 64, 43, 12, 1, false⟩, ⟨359, 363, 64, 43, 12, 1, false⟩,
   ⟨363, 367, 64, 43, 11, 1, false⟩, ⟨367, 371, 64, 43, 11, 1, false⟩,
   ⟨371, 375, 64, 43, 11, 1, false⟩, ⟨375, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 383, 64, 43, 10, 1, false⟩]
def pcp130_od3_s0_boxes_c1 : List OddFastBox :=
  [⟨383, 387, 64, 43, 10, 1, false⟩, ⟨387, 391, 64, 42, 10, 1, false⟩,
   ⟨391, 395, 64, 42, 10, 1, false⟩, ⟨395, 399, 64, 42, 10, 1, false⟩,
   ⟨399, 403, 64, 42, 10, 1, false⟩, ⟨403, 407, 64, 42, 10, 1, false⟩,
   ⟨407, 411, 64, 42, 10, 1, false⟩, ⟨411, 415, 64, 42, 10, 1, false⟩,
   ⟨415, 419, 64, 42, 9, 1, false⟩, ⟨419, 423, 64, 42, 9, 1, false⟩,
   ⟨423, 427, 64, 42, 9, 1, false⟩, ⟨427, 431, 64, 42, 9, 1, false⟩,
   ⟨431, 435, 64, 42, 9, 1, false⟩, ⟨435, 439, 64, 42, 9, 1, false⟩,
   ⟨439, 443, 64, 42, 9, 1, false⟩, ⟨443, 447, 64, 42, 9, 1, false⟩,
   ⟨447, 451, 64, 42, 9, 1, false⟩, ⟨451, 455, 64, 41, 9, 1, false⟩,
   ⟨455, 459, 64, 41, 8, 1, false⟩, ⟨459, 463, 64, 41, 8, 1, false⟩,
   ⟨463, 467, 64, 41, 8, 1, false⟩, ⟨467, 471, 64, 41, 8, 1, false⟩,
   ⟨471, 475, 64, 41, 8, 1, false⟩, ⟨475, 479, 64, 41, 8, 1, false⟩,
   ⟨479, 487, 64, 41, 11, 1, false⟩, ⟨487, 495, 64, 41, 10, 1, false⟩,
   ⟨495, 503, 64, 41, 9, 1, false⟩, ⟨503, 511, 64, 41, 9, 1, false⟩,
   ⟨511, 519, 64, 41, 8, 1, false⟩, ⟨519, 527, 64, 40, 8, 1, false⟩,
   ⟨527, 535, 64, 40, 8, 1, false⟩, ⟨535, 543, 64, 40, 8, 1, false⟩,
   ⟨543, 551, 64, 40, 7, 1, false⟩, ⟨551, 559, 64, 40, 7, 1, false⟩,
   ⟨559, 567, 64, 40, 7, 1, false⟩, ⟨567, 575, 64, 40, 7, 1, false⟩,
   ⟨575, 583, 64, 40, 7, 1, false⟩, ⟨583, 591, 64, 39, 7, 1, false⟩,
   ⟨591, 599, 64, 39, 6, 1, false⟩, ⟨599, 615, 64, 39, 10, 1, false⟩,
   ⟨615, 631, 64, 39, 8, 1, false⟩, ⟨631, 647, 64, 39, 7, 1, false⟩,
   ⟨647, 663, 64, 38, 7, 1, false⟩, ⟨663, 679, 64, 38, 7, 1, false⟩,
   ⟨679, 695, 64, 38, 6, 1, false⟩, ⟨695, 711, 64, 38, 7, 0, false⟩,
   ⟨711, 727, 64, 37, 7, 0, false⟩, ⟨727, 743, 64, 37, 6, 0, false⟩,
   ⟨743, 759, 64, 37, 6, 0, false⟩, ⟨759, 775, 64, 37, 5, 0, false⟩,
   ⟨775, 807, 64, 36, 7, 1, false⟩, ⟨807, 839, 64, 36, 7, 0, false⟩,
   ⟨839, 871, 64, 35, 6, 0, false⟩, ⟨871, 903, 64, 35, 6, 0, false⟩,
   ⟨903, 935, 64, 34, 5, 0, false⟩, ⟨935, 967, 64, 34, 5, 0, false⟩,
   ⟨967, 999, 64, 33, 5, 0, false⟩, ⟨999, 1031, 64, 33, 5, 0, false⟩,
   ⟨1031, 1063, 64, 32, 4, 0, false⟩, ⟨1063, 1127, 64, 32, 7, 0, false⟩]
def pcp130_od3_s0_boxes_c2 : List OddFastBox :=
  [⟨1127, 1191, 64, 31, 6, 0, false⟩, ⟨1191, 1255, 64, 30, 5, 0, false⟩,
   ⟨1255, 1319, 64, 29, 5, 0, false⟩, ⟨1319, 1383, 64, 28, 5, 0, false⟩,
   ⟨1383, 1447, 64, 27, 4, 0, false⟩, ⟨1447, 1511, 64, 26, 4, 0, false⟩,
   ⟨1511, 1575, 64, 25, 4, 0, false⟩, ⟨1575, 1639, 64, 24, 4, 0, false⟩,
   ⟨1639, 1767, 64, 23, 6, 0, false⟩, ⟨1767, 1895, 64, 21, 5, 0, false⟩,
   ⟨1895, 2023, 64, 19, 5, 0, false⟩, ⟨2023, 2151, 64, 17, 5, 0, false⟩,
   ⟨2151, 2279, 64, 15, 4, 0, false⟩, ⟨2279, 2407, 64, 13, 4, 0, false⟩,
   ⟨2407, 2535, 64, 11, 4, 0, false⟩, ⟨2535, 2663, 64, 9, 4, 0, false⟩,
   ⟨2663, 2791, 64, 7, 4, 0, false⟩, ⟨2791, 3047, 64, 5, 5, 0, false⟩,
   ⟨3047, 3072, 64, 1, 1, 0, false⟩]
def pcp130_od3_s0_boxes : List OddFastBox :=
  pcp130_od3_s0_boxes_c0 ++ pcp130_od3_s0_boxes_c1 ++ pcp130_od3_s0_boxes_c2
private theorem pcp130_od3_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 3 48 1 3072 64
      383 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 3 48 1 3072 64
      64 16 (pcp130_od3_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_59 <|
  hr
private theorem pcp130_od3_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 3 48 1 3072 64
      1127 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 3 48 1 3072 64
      383 64 (pcp130_od3_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_119 <|
  hr
private theorem pcp130_od3_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 3 48 1 3072 64
      1127 64 pcp130_od3_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od3_s0_138 <|
  checkOddSegFast_nil (by decide)
theorem pcp130_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 3 48 1 3072 64
      64 16 pcp130_od3_s0_boxes = true :=
  pcp130_od3_s0_ok_s0 <|
  pcp130_od3_s0_ok_s1 <|
  pcp130_od3_s0_ok_last

theorem pcp130_od3_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 3
        64 16 3072 64) :=
  pcp130_oddSeg 3 64 16 (by decide) 3072 64 (by decide)
    pcp130_od3_s0_boxes rfl pcp130_od3_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
