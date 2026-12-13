/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_od5_0 :
    hr1l_00_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_1 :
    hr1l_00_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_2 :
    hr1l_00_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_3 :
    hr1l_00_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_4 :
    hr1l_00_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_5 :
    hr1l_00_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_6 :
    hr1l_00_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_7 :
    hr1l_00_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_8 :
    hr1l_00_odBoxOk 5
      ⟨202, 203, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_9 :
    hr1l_00_odBoxOk 5
      ⟨203, 204, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_10 :
    hr1l_00_odBoxOk 5
      ⟨204, 205, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_11 :
    hr1l_00_odBoxOk 5
      ⟨205, 206, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_12 :
    hr1l_00_odBoxOk 5
      ⟨206, 207, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_13 :
    hr1l_00_odBoxOk 5
      ⟨207, 208, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_14 :
    hr1l_00_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_15 :
    hr1l_00_odBoxOk 5
      ⟨417, 419, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_16 :
    hr1l_00_odBoxOk 5
      ⟨419, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_17 :
    hr1l_00_odBoxOk 5
      ⟨421, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_18 :
    hr1l_00_odBoxOk 5
      ⟨423, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_19 :
    hr1l_00_odBoxOk 5
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_20 :
    hr1l_00_odBoxOk 5
      ⟨427, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_21 :
    hr1l_00_odBoxOk 5
      ⟨429, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_22 :
    hr1l_00_odBoxOk 5
      ⟨431, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_23 :
    hr1l_00_odBoxOk 5
      ⟨433, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_24 :
    hr1l_00_odBoxOk 5
      ⟨435, 437, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_25 :
    hr1l_00_odBoxOk 5
      ⟨437, 438, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_26 :
    hr1l_00_odBoxOk 5
      ⟨438, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_27 :
    hr1l_00_odBoxOk 5
      ⟨439, 440, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_28 :
    hr1l_00_odBoxOk 5
      ⟨440, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_29 :
    hr1l_00_odBoxOk 5
      ⟨441, 442, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_30 :
    hr1l_00_odBoxOk 5
      ⟨442, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_31 :
    hr1l_00_odBoxOk 5
      ⟨443, 444, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_32 :
    hr1l_00_odBoxOk 5
      ⟨444, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_33 :
    hr1l_00_odBoxOk 5
      ⟨445, 446, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_34 :
    hr1l_00_odBoxOk 5
      ⟨446, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_35 :
    hr1l_00_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_36 :
    hr1l_00_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_37 :
    hr1l_00_odBoxOk 5
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_38 :
    hr1l_00_odBoxOk 5
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_39 :
    hr1l_00_odBoxOk 5
      ⟨451, 453, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_40 :
    hr1l_00_odBoxOk 5
      ⟨453, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_41 :
    hr1l_00_odBoxOk 5
      ⟨455, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_42 :
    hr1l_00_odBoxOk 5
      ⟨457, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_43 :
    hr1l_00_odBoxOk 5
      ⟨459, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_44 :
    hr1l_00_odBoxOk 5
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_45 :
    hr1l_00_odBoxOk 5
      ⟨463, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_46 :
    hr1l_00_odBoxOk 5
      ⟨465, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_47 :
    hr1l_00_odBoxOk 5
      ⟨469, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_48 :
    hr1l_00_odBoxOk 5
      ⟨473, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_49 :
    hr1l_00_odBoxOk 5
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_50 :
    hr1l_00_odBoxOk 5
      ⟨481, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_51 :
    hr1l_00_odBoxOk 5
      ⟨485, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_52 :
    hr1l_00_odBoxOk 5
      ⟨489, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_53 :
    hr1l_00_odBoxOk 5
      ⟨497, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_54 :
    hr1l_00_odBoxOk 5
      ⟨505, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_55 :
    hr1l_00_odBoxOk 5
      ⟨513, 521, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_56 :
    hr1l_00_odBoxOk 5
      ⟨521, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_57 :
    hr1l_00_odBoxOk 5
      ⟨529, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_58 :
    hr1l_00_odBoxOk 5
      ⟨537, 545, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_59 :
    hr1l_00_odBoxOk 5
      ⟨545, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_60 :
    hr1l_00_odBoxOk 5
      ⟨561, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_61 :
    hr1l_00_odBoxOk 5
      ⟨577, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_62 :
    hr1l_00_odBoxOk 5
      ⟨593, 609, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_63 :
    hr1l_00_odBoxOk 5
      ⟨609, 625, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_64 :
    hr1l_00_odBoxOk 5
      ⟨625, 641, 64, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_65 :
    hr1l_00_odBoxOk 5
      ⟨641, 657, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_66 :
    hr1l_00_odBoxOk 5
      ⟨657, 673, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_67 :
    hr1l_00_odBoxOk 5
      ⟨673, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_68 :
    hr1l_00_odBoxOk 5
      ⟨705, 737, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_69 :
    hr1l_00_odBoxOk 5
      ⟨737, 769, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_70 :
    hr1l_00_odBoxOk 5
      ⟨769, 801, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_71 :
    hr1l_00_odBoxOk 5
      ⟨801, 833, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_72 :
    hr1l_00_odBoxOk 5
      ⟨833, 865, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_73 :
    hr1l_00_odBoxOk 5
      ⟨865, 897, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_74 :
    hr1l_00_odBoxOk 5
      ⟨897, 929, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_75 :
    hr1l_00_odBoxOk 5
      ⟨929, 961, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_76 :
    hr1l_00_odBoxOk 5
      ⟨961, 1025, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_77 :
    hr1l_00_odBoxOk 5
      ⟨1025, 1089, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_78 :
    hr1l_00_odBoxOk 5
      ⟨1089, 1153, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_79 :
    hr1l_00_odBoxOk 5
      ⟨1153, 1217, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_80 :
    hr1l_00_odBoxOk 5
      ⟨1217, 1281, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_81 :
    hr1l_00_odBoxOk 5
      ⟨1281, 1345, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_82 :
    hr1l_00_odBoxOk 5
      ⟨1345, 1409, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_83 :
    hr1l_00_odBoxOk 5
      ⟨1409, 1473, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_84 :
    hr1l_00_odBoxOk 5
      ⟨1473, 1537, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_85 :
    hr1l_00_odBoxOk 5
      ⟨1537, 1601, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_86 :
    hr1l_00_odBoxOk 5
      ⟨1601, 1729, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_87 :
    hr1l_00_odBoxOk 5
      ⟨1729, 1857, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_88 :
    hr1l_00_odBoxOk 5
      ⟨1857, 1985, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_89 :
    hr1l_00_odBoxOk 5
      ⟨1985, 2113, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_90 :
    hr1l_00_odBoxOk 5
      ⟨2113, 2241, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_91 :
    hr1l_00_odBoxOk 5
      ⟨2241, 2369, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_92 :
    hr1l_00_odBoxOk 5
      ⟨2369, 2497, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_93 :
    hr1l_00_odBoxOk 5
      ⟨2497, 2625, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_94 :
    hr1l_00_odBoxOk 5
      ⟨2625, 2753, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_95 :
    hr1l_00_odBoxOk 5
      ⟨2753, 2881, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_96 :
    hr1l_00_odBoxOk 5
      ⟨2881, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 5
      48 1
      561 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 5
      48 1
      6 1 (hr1l_00_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_59 <|
  hr
private theorem hr1l_00_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 5
      48 1
      561 64 hr1l_00_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od5_96 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr1l_00_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 5
      48 1
      6 1 hr1l_00_od5_boxes = true :=
  hr1l_00_od5_ok_s0 <|
  hr1l_00_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
