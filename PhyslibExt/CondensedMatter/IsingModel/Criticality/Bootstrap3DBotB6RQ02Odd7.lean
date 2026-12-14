/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ02Core

/-!
# Mixed Odd Chunk 7 for `[0.517,0.51735]x[1.3962,1.3964]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6rq_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_02_od7_0 :
    b6rq_02_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_1 :
    b6rq_02_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_2 :
    b6rq_02_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_3 :
    b6rq_02_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_4 :
    b6rq_02_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_5 :
    b6rq_02_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_6 :
    b6rq_02_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_7 :
    b6rq_02_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_8 :
    b6rq_02_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_9 :
    b6rq_02_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_10 :
    b6rq_02_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_11 :
    b6rq_02_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_12 :
    b6rq_02_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_13 :
    b6rq_02_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_14 :
    b6rq_02_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_15 :
    b6rq_02_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_16 :
    b6rq_02_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_17 :
    b6rq_02_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_18 :
    b6rq_02_odBoxOk 7
      ⟨567, 568, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_19 :
    b6rq_02_odBoxOk 7
      ⟨568, 569, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_20 :
    b6rq_02_odBoxOk 7
      ⟨569, 570, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_21 :
    b6rq_02_odBoxOk 7
      ⟨285, 286, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_22 :
    b6rq_02_odBoxOk 7
      ⟨286, 287, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_23 :
    b6rq_02_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_24 :
    b6rq_02_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_25 :
    b6rq_02_odBoxOk 7
      ⟨289, 291, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_26 :
    b6rq_02_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_27 :
    b6rq_02_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_28 :
    b6rq_02_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_29 :
    b6rq_02_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_30 :
    b6rq_02_odBoxOk 7
      ⟨299, 303, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_31 :
    b6rq_02_odBoxOk 7
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_32 :
    b6rq_02_odBoxOk 7
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_33 :
    b6rq_02_odBoxOk 7
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_34 :
    b6rq_02_odBoxOk 7
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_35 :
    b6rq_02_odBoxOk 7
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_36 :
    b6rq_02_odBoxOk 7
      ⟨323, 327, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_37 :
    b6rq_02_odBoxOk 7
      ⟨327, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_38 :
    b6rq_02_odBoxOk 7
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_39 :
    b6rq_02_odBoxOk 7
      ⟨343, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_40 :
    b6rq_02_odBoxOk 7
      ⟨351, 359, 32, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_41 :
    b6rq_02_odBoxOk 7
      ⟨359, 367, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_42 :
    b6rq_02_odBoxOk 7
      ⟨367, 375, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_43 :
    b6rq_02_odBoxOk 7
      ⟨375, 383, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_44 :
    b6rq_02_odBoxOk 7
      ⟨383, 391, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_45 :
    b6rq_02_odBoxOk 7
      ⟨391, 399, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_46 :
    b6rq_02_odBoxOk 7
      ⟨399, 407, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_47 :
    b6rq_02_odBoxOk 7
      ⟨407, 423, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_48 :
    b6rq_02_odBoxOk 7
      ⟨423, 439, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_49 :
    b6rq_02_odBoxOk 7
      ⟨439, 455, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_50 :
    b6rq_02_odBoxOk 7
      ⟨455, 471, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_51 :
    b6rq_02_odBoxOk 7
      ⟨471, 487, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_52 :
    b6rq_02_odBoxOk 7
      ⟨487, 503, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_53 :
    b6rq_02_odBoxOk 7
      ⟨503, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_54 :
    b6rq_02_odBoxOk 7
      ⟨519, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_55 :
    b6rq_02_odBoxOk 7
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_56 :
    b6rq_02_odBoxOk 7
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_57 :
    b6rq_02_odBoxOk 7
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_58 :
    b6rq_02_odBoxOk 7
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_59 :
    b6rq_02_odBoxOk 7
      ⟨599, 615, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_60 :
    b6rq_02_odBoxOk 7
      ⟨615, 631, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_61 :
    b6rq_02_odBoxOk 7
      ⟨631, 647, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_62 :
    b6rq_02_odBoxOk 7
      ⟨647, 679, 32, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_63 :
    b6rq_02_odBoxOk 7
      ⟨679, 711, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_64 :
    b6rq_02_odBoxOk 7
      ⟨711, 743, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_65 :
    b6rq_02_odBoxOk 7
      ⟨743, 775, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_66 :
    b6rq_02_odBoxOk 7
      ⟨775, 807, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_67 :
    b6rq_02_odBoxOk 7
      ⟨807, 839, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_68 :
    b6rq_02_odBoxOk 7
      ⟨839, 871, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_69 :
    b6rq_02_odBoxOk 7
      ⟨871, 903, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_70 :
    b6rq_02_odBoxOk 7
      ⟨903, 935, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_71 :
    b6rq_02_odBoxOk 7
      ⟨935, 967, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_72 :
    b6rq_02_odBoxOk 7
      ⟨967, 999, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_73 :
    b6rq_02_odBoxOk 7
      ⟨999, 1031, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_74 :
    b6rq_02_odBoxOk 7
      ⟨1031, 1063, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_75 :
    b6rq_02_odBoxOk 7
      ⟨1063, 1095, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_76 :
    b6rq_02_odBoxOk 7
      ⟨1095, 1127, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_77 :
    b6rq_02_odBoxOk 7
      ⟨1127, 1159, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_78 :
    b6rq_02_odBoxOk 7
      ⟨1159, 1223, 32, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_79 :
    b6rq_02_odBoxOk 7
      ⟨1223, 1287, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_80 :
    b6rq_02_odBoxOk 7
      ⟨1287, 1351, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_81 :
    b6rq_02_odBoxOk 7
      ⟨1351, 1415, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_82 :
    b6rq_02_odBoxOk 7
      ⟨2830, 2951, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_83 :
    b6rq_02_odBoxOk 7
      ⟨2951, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_02_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_02_pPos b6rq_02_pNeg b6rq_02_pPosCol b6rq_02_pNegCol
      10340 10347 27924 27928 20000 7
      48 1
      615 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_02_pPos b6rq_02_pNeg b6rq_02_pPosCol b6rq_02_pNegCol
      10340 10347 27924 27928 20000 7
      48 1
      8 1 (b6rq_02_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_59 <|
  hr
private theorem b6rq_02_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_02_pPos b6rq_02_pNeg b6rq_02_pPosCol b6rq_02_pNegCol
      10340 10347 27924 27928 20000 7
      48 1
      615 32 b6rq_02_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_02_od7_83 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_02_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_02_pPos b6rq_02_pNeg b6rq_02_pPosCol b6rq_02_pNegCol
      10340 10347 27924 27928 20000 7
      48 1
      8 1 b6rq_02_od7_boxes = true :=
  b6rq_02_od7_ok_s0 <|
  b6rq_02_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
