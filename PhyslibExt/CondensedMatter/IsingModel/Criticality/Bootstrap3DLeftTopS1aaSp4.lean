/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aaCore

/-!
# Single-Correlator Spinning Continuum Chunk 4 for `[0.500000, 0.500750], e >= 1.0900` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS1aa` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1aa_sp10_0 :
    ltS1aa_boxOk 10 ⟨1408, 1409, 128, 15, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_1 :
    ltS1aa_boxOk 10 ⟨1409, 1410, 128, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_2 :
    ltS1aa_boxOk 10 ⟨705, 706, 64, 15, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_3 :
    ltS1aa_boxOk 10 ⟨706, 707, 64, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_4 :
    ltS1aa_boxOk 10 ⟨707, 708, 64, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_5 :
    ltS1aa_boxOk 10 ⟨708, 709, 64, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_6 :
    ltS1aa_boxOk 10 ⟨709, 710, 64, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_7 :
    ltS1aa_boxOk 10 ⟨710, 711, 64, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_8 :
    ltS1aa_boxOk 10 ⟨711, 712, 64, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_9 :
    ltS1aa_boxOk 10 ⟨356, 357, 32, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_10 :
    ltS1aa_boxOk 10 ⟨357, 358, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_11 :
    ltS1aa_boxOk 10 ⟨358, 359, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_12 :
    ltS1aa_boxOk 10 ⟨359, 360, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_13 :
    ltS1aa_boxOk 10 ⟨360, 361, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_14 :
    ltS1aa_boxOk 10 ⟨361, 362, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_15 :
    ltS1aa_boxOk 10 ⟨362, 363, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_16 :
    ltS1aa_boxOk 10 ⟨363, 364, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_17 :
    ltS1aa_boxOk 10 ⟨364, 365, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_18 :
    ltS1aa_boxOk 10 ⟨365, 366, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_19 :
    ltS1aa_boxOk 10 ⟨366, 367, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_20 :
    ltS1aa_boxOk 10 ⟨367, 368, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_21 :
    ltS1aa_boxOk 10 ⟨368, 369, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_22 :
    ltS1aa_boxOk 10 ⟨369, 370, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_23 :
    ltS1aa_boxOk 10 ⟨370, 371, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_24 :
    ltS1aa_boxOk 10 ⟨371, 373, 32, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_25 :
    ltS1aa_boxOk 10 ⟨373, 375, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_26 :
    ltS1aa_boxOk 10 ⟨375, 377, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_27 :
    ltS1aa_boxOk 10 ⟨377, 379, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_28 :
    ltS1aa_boxOk 10 ⟨379, 381, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_29 :
    ltS1aa_boxOk 10 ⟨381, 383, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_30 :
    ltS1aa_boxOk 10 ⟨383, 385, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_31 :
    ltS1aa_boxOk 10 ⟨385, 387, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_32 :
    ltS1aa_boxOk 10 ⟨387, 389, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_33 :
    ltS1aa_boxOk 10 ⟨389, 391, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_34 :
    ltS1aa_boxOk 10 ⟨391, 393, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_35 :
    ltS1aa_boxOk 10 ⟨393, 395, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_36 :
    ltS1aa_boxOk 10 ⟨395, 397, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_37 :
    ltS1aa_boxOk 10 ⟨397, 399, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_38 :
    ltS1aa_boxOk 10 ⟨399, 401, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_39 :
    ltS1aa_boxOk 10 ⟨401, 403, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_40 :
    ltS1aa_boxOk 10 ⟨403, 405, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_41 :
    ltS1aa_boxOk 10 ⟨405, 407, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_42 :
    ltS1aa_boxOk 10 ⟨407, 409, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_43 :
    ltS1aa_boxOk 10 ⟨409, 411, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_44 :
    ltS1aa_boxOk 10 ⟨411, 413, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_45 :
    ltS1aa_boxOk 10 ⟨413, 415, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_46 :
    ltS1aa_boxOk 10 ⟨415, 417, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_47 :
    ltS1aa_boxOk 10 ⟨417, 419, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_48 :
    ltS1aa_boxOk 10 ⟨419, 421, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_49 :
    ltS1aa_boxOk 10 ⟨421, 423, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_50 :
    ltS1aa_boxOk 10 ⟨423, 425, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_51 :
    ltS1aa_boxOk 10 ⟨425, 427, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_52 :
    ltS1aa_boxOk 10 ⟨427, 429, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_53 :
    ltS1aa_boxOk 10 ⟨429, 431, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_54 :
    ltS1aa_boxOk 10 ⟨431, 433, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_55 :
    ltS1aa_boxOk 10 ⟨433, 435, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_56 :
    ltS1aa_boxOk 10 ⟨435, 437, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_57 :
    ltS1aa_boxOk 10 ⟨437, 439, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_58 :
    ltS1aa_boxOk 10 ⟨439, 441, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_59 :
    ltS1aa_boxOk 10 ⟨441, 443, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_60 :
    ltS1aa_boxOk 10 ⟨443, 445, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_61 :
    ltS1aa_boxOk 10 ⟨445, 447, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_62 :
    ltS1aa_boxOk 10 ⟨447, 451, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_63 :
    ltS1aa_boxOk 10 ⟨451, 455, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_64 :
    ltS1aa_boxOk 10 ⟨455, 459, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_65 :
    ltS1aa_boxOk 10 ⟨459, 463, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_66 :
    ltS1aa_boxOk 10 ⟨463, 467, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_67 :
    ltS1aa_boxOk 10 ⟨467, 471, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_68 :
    ltS1aa_boxOk 10 ⟨471, 475, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_69 :
    ltS1aa_boxOk 10 ⟨475, 479, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_70 :
    ltS1aa_boxOk 10 ⟨479, 483, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_71 :
    ltS1aa_boxOk 10 ⟨483, 487, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_72 :
    ltS1aa_boxOk 10 ⟨487, 491, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_73 :
    ltS1aa_boxOk 10 ⟨491, 495, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_74 :
    ltS1aa_boxOk 10 ⟨495, 499, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_75 :
    ltS1aa_boxOk 10 ⟨499, 503, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_76 :
    ltS1aa_boxOk 10 ⟨503, 511, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_77 :
    ltS1aa_boxOk 10 ⟨511, 519, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_78 :
    ltS1aa_boxOk 10 ⟨519, 527, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_79 :
    ltS1aa_boxOk 10 ⟨527, 535, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_80 :
    ltS1aa_boxOk 10 ⟨535, 543, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_81 :
    ltS1aa_boxOk 10 ⟨543, 551, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_82 :
    ltS1aa_boxOk 10 ⟨551, 559, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_83 :
    ltS1aa_boxOk 10 ⟨559, 567, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_84 :
    ltS1aa_boxOk 10 ⟨567, 575, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_85 :
    ltS1aa_boxOk 10 ⟨575, 583, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_86 :
    ltS1aa_boxOk 10 ⟨583, 591, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_87 :
    ltS1aa_boxOk 10 ⟨591, 607, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_88 :
    ltS1aa_boxOk 10 ⟨607, 623, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_89 :
    ltS1aa_boxOk 10 ⟨623, 639, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_90 :
    ltS1aa_boxOk 10 ⟨639, 655, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_91 :
    ltS1aa_boxOk 10 ⟨655, 671, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_92 :
    ltS1aa_boxOk 10 ⟨671, 687, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_93 :
    ltS1aa_boxOk 10 ⟨687, 703, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_94 :
    ltS1aa_boxOk 10 ⟨703, 719, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_95 :
    ltS1aa_boxOk 10 ⟨719, 735, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_96 :
    ltS1aa_boxOk 10 ⟨735, 751, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_97 :
    ltS1aa_boxOk 10 ⟨751, 783, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_98 :
    ltS1aa_boxOk 10 ⟨783, 815, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_99 :
    ltS1aa_boxOk 10 ⟨815, 847, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_100 :
    ltS1aa_boxOk 10 ⟨847, 879, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_101 :
    ltS1aa_boxOk 10 ⟨879, 911, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_102 :
    ltS1aa_boxOk 10 ⟨911, 943, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_103 :
    ltS1aa_boxOk 10 ⟨943, 975, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_104 :
    ltS1aa_boxOk 10 ⟨975, 1007, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_105 :
    ltS1aa_boxOk 10 ⟨1007, 1039, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_106 :
    ltS1aa_boxOk 10 ⟨1039, 1071, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_107 :
    ltS1aa_boxOk 10 ⟨1071, 1135, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_108 :
    ltS1aa_boxOk 10 ⟨1135, 1199, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_109 :
    ltS1aa_boxOk 10 ⟨2398, 2479, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_110 :
    ltS1aa_boxOk 10 ⟨2479, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      10 40 1
      443 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      10 40 1
      11 1 (ltS1aa_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_59 <|
  hr
private theorem ltS1aa_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      10 40 1
      443 32 ltS1aa_sp10_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp10_110 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1aa_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      10 40 1
      11 1 ltS1aa_sp10_boxes = true :=
  ltS1aa_sp10_ok_s0 <|
  ltS1aa_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
