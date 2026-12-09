/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_od2_0 :
    lm217ba_odBoxOk 2 ⟨24, 25, 8, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_1 :
    lm217ba_odBoxOk 2 ⟨50, 51, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_2 :
    lm217ba_odBoxOk 2 ⟨51, 52, 16, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_3 :
    lm217ba_odBoxOk 2 ⟨104, 105, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_4 :
    lm217ba_odBoxOk 2 ⟨105, 106, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_5 :
    lm217ba_odBoxOk 2 ⟨212, 213, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_6 :
    lm217ba_odBoxOk 2 ⟨213, 214, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_7 :
    lm217ba_odBoxOk 2 ⟨214, 215, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_8 :
    lm217ba_odBoxOk 2 ⟨215, 217, 64, 37, 14, 4, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_9 :
    lm217ba_odBoxOk 2 ⟨217, 219, 64, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_10 :
    lm217ba_odBoxOk 2 ⟨219, 221, 64, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_11 :
    lm217ba_odBoxOk 2 ⟨221, 225, 64, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_12 :
    lm217ba_odBoxOk 2 ⟨225, 227, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_13 :
    lm217ba_odBoxOk 2 ⟨227, 231, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_14 :
    lm217ba_odBoxOk 2 ⟨231, 235, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_15 :
    lm217ba_odBoxOk 2 ⟨235, 239, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_16 :
    lm217ba_odBoxOk 2 ⟨239, 243, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_17 :
    lm217ba_odBoxOk 2 ⟨243, 247, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_18 :
    lm217ba_odBoxOk 2 ⟨247, 251, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_19 :
    lm217ba_odBoxOk 2 ⟨251, 255, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_20 :
    lm217ba_odBoxOk 2 ⟨255, 259, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_21 :
    lm217ba_odBoxOk 2 ⟨259, 267, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_22 :
    lm217ba_odBoxOk 2 ⟨267, 275, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_23 :
    lm217ba_odBoxOk 2 ⟨275, 279, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_24 :
    lm217ba_odBoxOk 2 ⟨279, 283, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_25 :
    lm217ba_odBoxOk 2 ⟨283, 287, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_26 :
    lm217ba_odBoxOk 2 ⟨287, 291, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_27 :
    lm217ba_odBoxOk 2 ⟨291, 295, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_28 :
    lm217ba_odBoxOk 2 ⟨295, 299, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_29 :
    lm217ba_odBoxOk 2 ⟨299, 303, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_30 :
    lm217ba_odBoxOk 2 ⟨303, 307, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_31 :
    lm217ba_odBoxOk 2 ⟨307, 309, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_32 :
    lm217ba_odBoxOk 2 ⟨309, 311, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_33 :
    lm217ba_odBoxOk 2 ⟨311, 313, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_34 :
    lm217ba_odBoxOk 2 ⟨313, 315, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_35 :
    lm217ba_odBoxOk 2 ⟨315, 317, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_36 :
    lm217ba_odBoxOk 2 ⟨317, 319, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_37 :
    lm217ba_odBoxOk 2 ⟨319, 321, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_38 :
    lm217ba_odBoxOk 2 ⟨321, 323, 64, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_39 :
    lm217ba_odBoxOk 2 ⟨323, 325, 64, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_40 :
    lm217ba_odBoxOk 2 ⟨325, 327, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_41 :
    lm217ba_odBoxOk 2 ⟨327, 331, 64, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_42 :
    lm217ba_odBoxOk 2 ⟨331, 335, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_43 :
    lm217ba_odBoxOk 2 ⟨335, 339, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_44 :
    lm217ba_odBoxOk 2 ⟨339, 343, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_45 :
    lm217ba_odBoxOk 2 ⟨343, 347, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_46 :
    lm217ba_odBoxOk 2 ⟨347, 355, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_47 :
    lm217ba_odBoxOk 2 ⟨355, 363, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_48 :
    lm217ba_odBoxOk 2 ⟨363, 371, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_49 :
    lm217ba_odBoxOk 2 ⟨371, 379, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_50 :
    lm217ba_odBoxOk 2 ⟨379, 387, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_51 :
    lm217ba_odBoxOk 2 ⟨387, 403, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_52 :
    lm217ba_odBoxOk 2 ⟨403, 419, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_53 :
    lm217ba_odBoxOk 2 ⟨419, 435, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_54 :
    lm217ba_odBoxOk 2 ⟨435, 451, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_55 :
    lm217ba_odBoxOk 2 ⟨451, 467, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_56 :
    lm217ba_odBoxOk 2 ⟨467, 483, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_57 :
    lm217ba_odBoxOk 2 ⟨483, 499, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_58 :
    lm217ba_odBoxOk 2 ⟨499, 531, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_59 :
    lm217ba_odBoxOk 2 ⟨531, 563, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_60 :
    lm217ba_odBoxOk 2 ⟨563, 595, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_61 :
    lm217ba_odBoxOk 2 ⟨595, 627, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_62 :
    lm217ba_odBoxOk 2 ⟨627, 659, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_63 :
    lm217ba_odBoxOk 2 ⟨659, 691, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_64 :
    lm217ba_odBoxOk 2 ⟨691, 723, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_65 :
    lm217ba_odBoxOk 2 ⟨723, 755, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_66 :
    lm217ba_odBoxOk 2 ⟨755, 787, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_67 :
    lm217ba_odBoxOk 2 ⟨787, 851, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_68 :
    lm217ba_odBoxOk 2 ⟨851, 915, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_69 :
    lm217ba_odBoxOk 2 ⟨915, 979, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_70 :
    lm217ba_odBoxOk 2 ⟨979, 1043, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_71 :
    lm217ba_odBoxOk 2 ⟨1043, 1107, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_72 :
    lm217ba_odBoxOk 2 ⟨1107, 1171, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_73 :
    lm217ba_odBoxOk 2 ⟨1171, 1235, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_74 :
    lm217ba_odBoxOk 2 ⟨1235, 1299, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_75 :
    lm217ba_odBoxOk 2 ⟨1299, 1363, 64, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_76 :
    lm217ba_odBoxOk 2 ⟨1363, 1427, 64, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_77 :
    lm217ba_odBoxOk 2 ⟨1427, 1555, 64, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_78 :
    lm217ba_odBoxOk 2 ⟨1555, 1683, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_79 :
    lm217ba_odBoxOk 2 ⟨1683, 1811, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_80 :
    lm217ba_odBoxOk 2 ⟨1811, 1939, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_81 :
    lm217ba_odBoxOk 2 ⟨1939, 2067, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_82 :
    lm217ba_odBoxOk 2 ⟨2067, 2195, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_83 :
    lm217ba_odBoxOk 2 ⟨2195, 2323, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_84 :
    lm217ba_odBoxOk 2 ⟨4646, 4883, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_85 :
    lm217ba_odBoxOk 2 ⟨4883, 5120, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od2_ok_s0 {rest : List OddFastBox}
    (hr :
      checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 2
      40 1
      563 64 rest = true) :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 2
      40 1
      3 1 (lm217ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_59 <|
  hr
private theorem lm217ba_od2_ok_last :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 2
      40 1
      563 64 lm217ba_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od2_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem lm217ba_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 2
      40 1
      3 1 lm217ba_od2_boxes = true :=
  lm217ba_od2_ok_s0 <|
  lm217ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
