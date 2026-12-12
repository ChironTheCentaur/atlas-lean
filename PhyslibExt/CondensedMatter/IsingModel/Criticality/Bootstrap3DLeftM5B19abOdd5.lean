/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B19abCore

/-!
# Mixed Odd Chunk 5 for `[0.51125,0.512]x[1.245,1.2475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m5b_19ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_19ab_od5_0 :
    m5b_19ab_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_1 :
    m5b_19ab_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_2 :
    m5b_19ab_odBoxOk 5
      ⟨98, 99, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_3 :
    m5b_19ab_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_4 :
    m5b_19ab_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_5 :
    m5b_19ab_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_6 :
    m5b_19ab_odBoxOk 5
      ⟨203, 204, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_7 :
    m5b_19ab_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_8 :
    m5b_19ab_odBoxOk 5
      ⟨205, 206, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_9 :
    m5b_19ab_odBoxOk 5
      ⟨206, 207, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_10 :
    m5b_19ab_odBoxOk 5
      ⟨207, 208, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_11 :
    m5b_19ab_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_12 :
    m5b_19ab_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_13 :
    m5b_19ab_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_14 :
    m5b_19ab_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_15 :
    m5b_19ab_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_16 :
    m5b_19ab_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_17 :
    m5b_19ab_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_18 :
    m5b_19ab_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_19 :
    m5b_19ab_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_20 :
    m5b_19ab_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_21 :
    m5b_19ab_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_22 :
    m5b_19ab_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_23 :
    m5b_19ab_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_24 :
    m5b_19ab_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_25 :
    m5b_19ab_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_26 :
    m5b_19ab_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_27 :
    m5b_19ab_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_28 :
    m5b_19ab_odBoxOk 5
      ⟨433, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_29 :
    m5b_19ab_odBoxOk 5
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_30 :
    m5b_19ab_odBoxOk 5
      ⟨437, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_31 :
    m5b_19ab_odBoxOk 5
      ⟨439, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_32 :
    m5b_19ab_odBoxOk 5
      ⟨441, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_33 :
    m5b_19ab_odBoxOk 5
      ⟨443, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_34 :
    m5b_19ab_odBoxOk 5
      ⟨445, 447, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_35 :
    m5b_19ab_odBoxOk 5
      ⟨447, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_36 :
    m5b_19ab_odBoxOk 5
      ⟨449, 451, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_37 :
    m5b_19ab_odBoxOk 5
      ⟨451, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_38 :
    m5b_19ab_odBoxOk 5
      ⟨453, 455, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_39 :
    m5b_19ab_odBoxOk 5
      ⟨455, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_40 :
    m5b_19ab_odBoxOk 5
      ⟨459, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_41 :
    m5b_19ab_odBoxOk 5
      ⟨463, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_42 :
    m5b_19ab_odBoxOk 5
      ⟨467, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_43 :
    m5b_19ab_odBoxOk 5
      ⟨471, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_44 :
    m5b_19ab_odBoxOk 5
      ⟨475, 479, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_45 :
    m5b_19ab_odBoxOk 5
      ⟨479, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_46 :
    m5b_19ab_odBoxOk 5
      ⟨483, 487, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_47 :
    m5b_19ab_odBoxOk 5
      ⟨487, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_48 :
    m5b_19ab_odBoxOk 5
      ⟨491, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_49 :
    m5b_19ab_odBoxOk 5
      ⟨495, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_50 :
    m5b_19ab_odBoxOk 5
      ⟨503, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_51 :
    m5b_19ab_odBoxOk 5
      ⟨511, 519, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_52 :
    m5b_19ab_odBoxOk 5
      ⟨519, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_53 :
    m5b_19ab_odBoxOk 5
      ⟨527, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_54 :
    m5b_19ab_odBoxOk 5
      ⟨535, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_55 :
    m5b_19ab_odBoxOk 5
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_56 :
    m5b_19ab_odBoxOk 5
      ⟨551, 559, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_57 :
    m5b_19ab_odBoxOk 5
      ⟨559, 567, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_58 :
    m5b_19ab_odBoxOk 5
      ⟨567, 575, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_59 :
    m5b_19ab_odBoxOk 5
      ⟨575, 591, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_60 :
    m5b_19ab_odBoxOk 5
      ⟨591, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_61 :
    m5b_19ab_odBoxOk 5
      ⟨607, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_62 :
    m5b_19ab_odBoxOk 5
      ⟨623, 639, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_63 :
    m5b_19ab_odBoxOk 5
      ⟨639, 655, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_64 :
    m5b_19ab_odBoxOk 5
      ⟨655, 671, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_65 :
    m5b_19ab_odBoxOk 5
      ⟨671, 687, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_66 :
    m5b_19ab_odBoxOk 5
      ⟨687, 703, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_67 :
    m5b_19ab_odBoxOk 5
      ⟨703, 719, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_68 :
    m5b_19ab_odBoxOk 5
      ⟨719, 735, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_69 :
    m5b_19ab_odBoxOk 5
      ⟨735, 767, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_70 :
    m5b_19ab_odBoxOk 5
      ⟨767, 799, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_71 :
    m5b_19ab_odBoxOk 5
      ⟨799, 831, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_72 :
    m5b_19ab_odBoxOk 5
      ⟨831, 863, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_73 :
    m5b_19ab_odBoxOk 5
      ⟨863, 895, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_74 :
    m5b_19ab_odBoxOk 5
      ⟨895, 927, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_75 :
    m5b_19ab_odBoxOk 5
      ⟨927, 959, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_76 :
    m5b_19ab_odBoxOk 5
      ⟨959, 991, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_77 :
    m5b_19ab_odBoxOk 5
      ⟨991, 1023, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_78 :
    m5b_19ab_odBoxOk 5
      ⟨1023, 1055, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_79 :
    m5b_19ab_odBoxOk 5
      ⟨1055, 1087, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_80 :
    m5b_19ab_odBoxOk 5
      ⟨1087, 1151, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_81 :
    m5b_19ab_odBoxOk 5
      ⟨1151, 1215, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_82 :
    m5b_19ab_odBoxOk 5
      ⟨1215, 1279, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_83 :
    m5b_19ab_odBoxOk 5
      ⟨1279, 1343, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_84 :
    m5b_19ab_odBoxOk 5
      ⟨1343, 1407, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_85 :
    m5b_19ab_odBoxOk 5
      ⟨1407, 1471, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_86 :
    m5b_19ab_odBoxOk 5
      ⟨1471, 1535, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_87 :
    m5b_19ab_odBoxOk 5
      ⟨1535, 1599, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_88 :
    m5b_19ab_odBoxOk 5
      ⟨1599, 1663, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_89 :
    m5b_19ab_odBoxOk 5
      ⟨1663, 1727, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_90 :
    m5b_19ab_odBoxOk 5
      ⟨1727, 1791, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_91 :
    m5b_19ab_odBoxOk 5
      ⟨1791, 1919, 64, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_92 :
    m5b_19ab_odBoxOk 5
      ⟨1919, 2047, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_93 :
    m5b_19ab_odBoxOk 5
      ⟨2047, 2175, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_94 :
    m5b_19ab_odBoxOk 5
      ⟨2175, 2303, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_95 :
    m5b_19ab_odBoxOk 5
      ⟨2303, 2431, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_96 :
    m5b_19ab_odBoxOk 5
      ⟨2431, 2559, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_97 :
    m5b_19ab_odBoxOk 5
      ⟨2559, 2687, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_98 :
    m5b_19ab_odBoxOk 5
      ⟨2687, 2815, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_99 :
    m5b_19ab_odBoxOk 5
      ⟨2815, 2943, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_100 :
    m5b_19ab_odBoxOk 5
      ⟨2943, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19ab_pPos m5b_19ab_pNeg m5b_19ab_pPosCol m5b_19ab_pNegCol
      2045 2048 4980 4990 4000 5
      48 1
      591 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19ab_pPos m5b_19ab_pNeg m5b_19ab_pPosCol m5b_19ab_pNegCol
      2045 2048 4980 4990 4000 5
      48 1
      6 1 (m5b_19ab_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_59 <|
  hr
private theorem m5b_19ab_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19ab_pPos m5b_19ab_pNeg m5b_19ab_pPosCol m5b_19ab_pNegCol
      2045 2048 4980 4990 4000 5
      48 1
      591 64 m5b_19ab_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od5_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_19ab_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19ab_pPos m5b_19ab_pNeg m5b_19ab_pPosCol m5b_19ab_pNegCol
      2045 2048 4980 4990 4000 5
      48 1
      6 1 m5b_19ab_od5_boxes = true :=
  m5b_19ab_od5_ok_s0 <|
  m5b_19ab_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
