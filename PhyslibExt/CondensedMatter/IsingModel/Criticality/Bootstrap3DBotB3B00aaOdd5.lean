/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00aaCore

/-!
# Mixed Odd Chunk 5 for `[0.517,0.5184]x[1.26,1.2615]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b3b_00aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_00aa_od5_0 :
    b3b_00aa_odBoxOk 5
      ⟨48, 49, 8, 42, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_1 :
    b3b_00aa_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_2 :
    b3b_00aa_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_3 :
    b3b_00aa_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_4 :
    b3b_00aa_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_5 :
    b3b_00aa_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_6 :
    b3b_00aa_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_7 :
    b3b_00aa_odBoxOk 5
      ⟨204, 205, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_8 :
    b3b_00aa_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_9 :
    b3b_00aa_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_10 :
    b3b_00aa_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_11 :
    b3b_00aa_odBoxOk 5
      ⟨413, 414, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_12 :
    b3b_00aa_odBoxOk 5
      ⟨414, 415, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_13 :
    b3b_00aa_odBoxOk 5
      ⟨415, 416, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_14 :
    b3b_00aa_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_15 :
    b3b_00aa_odBoxOk 5
      ⟨833, 834, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_16 :
    b3b_00aa_odBoxOk 5
      ⟨417, 418, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_17 :
    b3b_00aa_odBoxOk 5
      ⟨418, 419, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_18 :
    b3b_00aa_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_19 :
    b3b_00aa_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_20 :
    b3b_00aa_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_21 :
    b3b_00aa_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_22 :
    b3b_00aa_odBoxOk 5
      ⟨423, 425, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_23 :
    b3b_00aa_odBoxOk 5
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_24 :
    b3b_00aa_odBoxOk 5
      ⟨427, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_25 :
    b3b_00aa_odBoxOk 5
      ⟨429, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_26 :
    b3b_00aa_odBoxOk 5
      ⟨431, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_27 :
    b3b_00aa_odBoxOk 5
      ⟨433, 435, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_28 :
    b3b_00aa_odBoxOk 5
      ⟨435, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_29 :
    b3b_00aa_odBoxOk 5
      ⟨437, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_30 :
    b3b_00aa_odBoxOk 5
      ⟨439, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_31 :
    b3b_00aa_odBoxOk 5
      ⟨441, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_32 :
    b3b_00aa_odBoxOk 5
      ⟨443, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_33 :
    b3b_00aa_odBoxOk 5
      ⟨445, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_34 :
    b3b_00aa_odBoxOk 5
      ⟨447, 451, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_35 :
    b3b_00aa_odBoxOk 5
      ⟨451, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_36 :
    b3b_00aa_odBoxOk 5
      ⟨455, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_37 :
    b3b_00aa_odBoxOk 5
      ⟨459, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_38 :
    b3b_00aa_odBoxOk 5
      ⟨463, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_39 :
    b3b_00aa_odBoxOk 5
      ⟨467, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_40 :
    b3b_00aa_odBoxOk 5
      ⟨471, 475, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_41 :
    b3b_00aa_odBoxOk 5
      ⟨475, 479, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_42 :
    b3b_00aa_odBoxOk 5
      ⟨479, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_43 :
    b3b_00aa_odBoxOk 5
      ⟨483, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_44 :
    b3b_00aa_odBoxOk 5
      ⟨487, 491, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_45 :
    b3b_00aa_odBoxOk 5
      ⟨491, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_46 :
    b3b_00aa_odBoxOk 5
      ⟨493, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_47 :
    b3b_00aa_odBoxOk 5
      ⟨495, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_48 :
    b3b_00aa_odBoxOk 5
      ⟨497, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_49 :
    b3b_00aa_odBoxOk 5
      ⟨499, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_50 :
    b3b_00aa_odBoxOk 5
      ⟨501, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_51 :
    b3b_00aa_odBoxOk 5
      ⟨503, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_52 :
    b3b_00aa_odBoxOk 5
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_53 :
    b3b_00aa_odBoxOk 5
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_54 :
    b3b_00aa_odBoxOk 5
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_55 :
    b3b_00aa_odBoxOk 5
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_56 :
    b3b_00aa_odBoxOk 5
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_57 :
    b3b_00aa_odBoxOk 5
      ⟨515, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_58 :
    b3b_00aa_odBoxOk 5
      ⟨517, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_59 :
    b3b_00aa_odBoxOk 5
      ⟨519, 521, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_60 :
    b3b_00aa_odBoxOk 5
      ⟨521, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_61 :
    b3b_00aa_odBoxOk 5
      ⟨523, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_62 :
    b3b_00aa_odBoxOk 5
      ⟨525, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_63 :
    b3b_00aa_odBoxOk 5
      ⟨527, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_64 :
    b3b_00aa_odBoxOk 5
      ⟨529, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_65 :
    b3b_00aa_odBoxOk 5
      ⟨531, 535, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_66 :
    b3b_00aa_odBoxOk 5
      ⟨535, 539, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_67 :
    b3b_00aa_odBoxOk 5
      ⟨539, 543, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_68 :
    b3b_00aa_odBoxOk 5
      ⟨543, 547, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_69 :
    b3b_00aa_odBoxOk 5
      ⟨547, 551, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_70 :
    b3b_00aa_odBoxOk 5
      ⟨551, 555, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_71 :
    b3b_00aa_odBoxOk 5
      ⟨555, 559, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_72 :
    b3b_00aa_odBoxOk 5
      ⟨559, 563, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_73 :
    b3b_00aa_odBoxOk 5
      ⟨563, 567, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_74 :
    b3b_00aa_odBoxOk 5
      ⟨567, 571, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_75 :
    b3b_00aa_odBoxOk 5
      ⟨571, 575, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_76 :
    b3b_00aa_odBoxOk 5
      ⟨575, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_77 :
    b3b_00aa_odBoxOk 5
      ⟨579, 583, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_78 :
    b3b_00aa_odBoxOk 5
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_79 :
    b3b_00aa_odBoxOk 5
      ⟨587, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_80 :
    b3b_00aa_odBoxOk 5
      ⟨591, 599, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_81 :
    b3b_00aa_odBoxOk 5
      ⟨599, 607, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_82 :
    b3b_00aa_odBoxOk 5
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_83 :
    b3b_00aa_odBoxOk 5
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_84 :
    b3b_00aa_odBoxOk 5
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_85 :
    b3b_00aa_odBoxOk 5
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_86 :
    b3b_00aa_odBoxOk 5
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_87 :
    b3b_00aa_odBoxOk 5
      ⟨647, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_88 :
    b3b_00aa_odBoxOk 5
      ⟨655, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_89 :
    b3b_00aa_odBoxOk 5
      ⟨663, 671, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_90 :
    b3b_00aa_odBoxOk 5
      ⟨671, 679, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_91 :
    b3b_00aa_odBoxOk 5
      ⟨679, 687, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_92 :
    b3b_00aa_odBoxOk 5
      ⟨687, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_93 :
    b3b_00aa_odBoxOk 5
      ⟨695, 711, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_94 :
    b3b_00aa_odBoxOk 5
      ⟨711, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_95 :
    b3b_00aa_odBoxOk 5
      ⟨727, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_96 :
    b3b_00aa_odBoxOk 5
      ⟨743, 759, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_97 :
    b3b_00aa_odBoxOk 5
      ⟨759, 775, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_98 :
    b3b_00aa_odBoxOk 5
      ⟨775, 791, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_99 :
    b3b_00aa_odBoxOk 5
      ⟨791, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_100 :
    b3b_00aa_odBoxOk 5
      ⟨807, 823, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_101 :
    b3b_00aa_odBoxOk 5
      ⟨823, 839, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_102 :
    b3b_00aa_odBoxOk 5
      ⟨839, 855, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_103 :
    b3b_00aa_odBoxOk 5
      ⟨855, 871, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_104 :
    b3b_00aa_odBoxOk 5
      ⟨871, 887, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_105 :
    b3b_00aa_odBoxOk 5
      ⟨887, 903, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_106 :
    b3b_00aa_odBoxOk 5
      ⟨903, 919, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_107 :
    b3b_00aa_odBoxOk 5
      ⟨919, 951, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_108 :
    b3b_00aa_odBoxOk 5
      ⟨951, 983, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_109 :
    b3b_00aa_odBoxOk 5
      ⟨983, 1015, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_110 :
    b3b_00aa_odBoxOk 5
      ⟨1015, 1047, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_111 :
    b3b_00aa_odBoxOk 5
      ⟨1047, 1079, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_112 :
    b3b_00aa_odBoxOk 5
      ⟨1079, 1111, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_113 :
    b3b_00aa_odBoxOk 5
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_114 :
    b3b_00aa_odBoxOk 5
      ⟨1143, 1175, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_115 :
    b3b_00aa_odBoxOk 5
      ⟨1175, 1207, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_116 :
    b3b_00aa_odBoxOk 5
      ⟨1207, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_117 :
    b3b_00aa_odBoxOk 5
      ⟨1239, 1271, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_118 :
    b3b_00aa_odBoxOk 5
      ⟨1271, 1303, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_119 :
    b3b_00aa_odBoxOk 5
      ⟨1303, 1335, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_120 :
    b3b_00aa_odBoxOk 5
      ⟨1335, 1399, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_121 :
    b3b_00aa_odBoxOk 5
      ⟨1399, 1463, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_122 :
    b3b_00aa_odBoxOk 5
      ⟨1463, 1527, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_123 :
    b3b_00aa_odBoxOk 5
      ⟨1527, 1591, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_124 :
    b3b_00aa_odBoxOk 5
      ⟨1591, 1655, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_125 :
    b3b_00aa_odBoxOk 5
      ⟨1655, 1719, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_126 :
    b3b_00aa_odBoxOk 5
      ⟨1719, 1783, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_127 :
    b3b_00aa_odBoxOk 5
      ⟨1783, 1847, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_128 :
    b3b_00aa_odBoxOk 5
      ⟨1847, 1911, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_129 :
    b3b_00aa_odBoxOk 5
      ⟨1911, 1975, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_130 :
    b3b_00aa_odBoxOk 5
      ⟨1975, 2039, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_131 :
    b3b_00aa_odBoxOk 5
      ⟨2039, 2103, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_132 :
    b3b_00aa_odBoxOk 5
      ⟨2103, 2167, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_133 :
    b3b_00aa_odBoxOk 5
      ⟨2167, 2295, 64, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_134 :
    b3b_00aa_odBoxOk 5
      ⟨2295, 2423, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_135 :
    b3b_00aa_odBoxOk 5
      ⟨2423, 2551, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_136 :
    b3b_00aa_odBoxOk 5
      ⟨2551, 2679, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_137 :
    b3b_00aa_odBoxOk 5
      ⟨2679, 2807, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_138 :
    b3b_00aa_odBoxOk 5
      ⟨2807, 2935, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_139 :
    b3b_00aa_odBoxOk 5
      ⟨2935, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 5
      48 1
      521 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 5
      48 1
      6 1 (b3b_00aa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_59 <|
  hr
private theorem b3b_00aa_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 5
      48 1
      1335 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 5
      48 1
      521 64 (b3b_00aa_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_119 <|
  hr
private theorem b3b_00aa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 5
      48 1
      1335 64 b3b_00aa_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od5_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_00aa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 5
      48 1
      6 1 b3b_00aa_od5_boxes = true :=
  b3b_00aa_od5_ok_s0 <|
  b3b_00aa_od5_ok_s1 <|
  b3b_00aa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
