/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaCore

/-!
# Mixed Odd Chunk 7 for `[0.512375,0.51275]x[1.33375,1.334375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7ba_08babba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08babba_od7_0 :
    m7ba_08babba_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_1 :
    m7ba_08babba_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_2 :
    m7ba_08babba_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_3 :
    m7ba_08babba_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_4 :
    m7ba_08babba_odBoxOk 7
      ⟨133, 134, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_5 :
    m7ba_08babba_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_6 :
    m7ba_08babba_odBoxOk 7
      ⟨135, 136, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_7 :
    m7ba_08babba_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_8 :
    m7ba_08babba_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_9 :
    m7ba_08babba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_10 :
    m7ba_08babba_odBoxOk 7
      ⟨275, 277, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_11 :
    m7ba_08babba_odBoxOk 7
      ⟨277, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_12 :
    m7ba_08babba_odBoxOk 7
      ⟨279, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_13 :
    m7ba_08babba_odBoxOk 7
      ⟨281, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_14 :
    m7ba_08babba_odBoxOk 7
      ⟨283, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_15 :
    m7ba_08babba_odBoxOk 7
      ⟨285, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_16 :
    m7ba_08babba_odBoxOk 7
      ⟨287, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_17 :
    m7ba_08babba_odBoxOk 7
      ⟨289, 291, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_18 :
    m7ba_08babba_odBoxOk 7
      ⟨291, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_19 :
    m7ba_08babba_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_20 :
    m7ba_08babba_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_21 :
    m7ba_08babba_odBoxOk 7
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_22 :
    m7ba_08babba_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_23 :
    m7ba_08babba_odBoxOk 7
      ⟨301, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_24 :
    m7ba_08babba_odBoxOk 7
      ⟨303, 307, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_25 :
    m7ba_08babba_odBoxOk 7
      ⟨307, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_26 :
    m7ba_08babba_odBoxOk 7
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_27 :
    m7ba_08babba_odBoxOk 7
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_28 :
    m7ba_08babba_odBoxOk 7
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_29 :
    m7ba_08babba_odBoxOk 7
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_30 :
    m7ba_08babba_odBoxOk 7
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_31 :
    m7ba_08babba_odBoxOk 7
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_32 :
    m7ba_08babba_odBoxOk 7
      ⟨335, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_33 :
    m7ba_08babba_odBoxOk 7
      ⟨339, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_34 :
    m7ba_08babba_odBoxOk 7
      ⟨343, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_35 :
    m7ba_08babba_odBoxOk 7
      ⟨347, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_36 :
    m7ba_08babba_odBoxOk 7
      ⟨351, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_37 :
    m7ba_08babba_odBoxOk 7
      ⟨355, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_38 :
    m7ba_08babba_odBoxOk 7
      ⟨363, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_39 :
    m7ba_08babba_odBoxOk 7
      ⟨371, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_40 :
    m7ba_08babba_odBoxOk 7
      ⟨379, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_41 :
    m7ba_08babba_odBoxOk 7
      ⟨387, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_42 :
    m7ba_08babba_odBoxOk 7
      ⟨395, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_43 :
    m7ba_08babba_odBoxOk 7
      ⟨403, 411, 32, 36, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_44 :
    m7ba_08babba_odBoxOk 7
      ⟨411, 419, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_45 :
    m7ba_08babba_odBoxOk 7
      ⟨419, 427, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_46 :
    m7ba_08babba_odBoxOk 7
      ⟨427, 435, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_47 :
    m7ba_08babba_odBoxOk 7
      ⟨435, 443, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_48 :
    m7ba_08babba_odBoxOk 7
      ⟨443, 451, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_49 :
    m7ba_08babba_odBoxOk 7
      ⟨451, 459, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_50 :
    m7ba_08babba_odBoxOk 7
      ⟨459, 475, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_51 :
    m7ba_08babba_odBoxOk 7
      ⟨475, 491, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_52 :
    m7ba_08babba_odBoxOk 7
      ⟨491, 507, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_53 :
    m7ba_08babba_odBoxOk 7
      ⟨507, 523, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_54 :
    m7ba_08babba_odBoxOk 7
      ⟨523, 539, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_55 :
    m7ba_08babba_odBoxOk 7
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_56 :
    m7ba_08babba_odBoxOk 7
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_57 :
    m7ba_08babba_odBoxOk 7
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_58 :
    m7ba_08babba_odBoxOk 7
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_59 :
    m7ba_08babba_odBoxOk 7
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_60 :
    m7ba_08babba_odBoxOk 7
      ⟨619, 635, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_61 :
    m7ba_08babba_odBoxOk 7
      ⟨635, 651, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_62 :
    m7ba_08babba_odBoxOk 7
      ⟨651, 683, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_63 :
    m7ba_08babba_odBoxOk 7
      ⟨683, 715, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_64 :
    m7ba_08babba_odBoxOk 7
      ⟨715, 747, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_65 :
    m7ba_08babba_odBoxOk 7
      ⟨747, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_66 :
    m7ba_08babba_odBoxOk 7
      ⟨779, 811, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_67 :
    m7ba_08babba_odBoxOk 7
      ⟨811, 843, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_68 :
    m7ba_08babba_odBoxOk 7
      ⟨843, 875, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_69 :
    m7ba_08babba_odBoxOk 7
      ⟨875, 907, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_70 :
    m7ba_08babba_odBoxOk 7
      ⟨907, 939, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_71 :
    m7ba_08babba_odBoxOk 7
      ⟨939, 971, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_72 :
    m7ba_08babba_odBoxOk 7
      ⟨971, 1003, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_73 :
    m7ba_08babba_odBoxOk 7
      ⟨1003, 1035, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_74 :
    m7ba_08babba_odBoxOk 7
      ⟨1035, 1099, 32, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_75 :
    m7ba_08babba_odBoxOk 7
      ⟨1099, 1163, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_76 :
    m7ba_08babba_odBoxOk 7
      ⟨1163, 1227, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_77 :
    m7ba_08babba_odBoxOk 7
      ⟨1227, 1291, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_78 :
    m7ba_08babba_odBoxOk 7
      ⟨1291, 1355, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_79 :
    m7ba_08babba_odBoxOk 7
      ⟨1355, 1419, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_80 :
    m7ba_08babba_odBoxOk 7
      ⟨2838, 2955, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_81 :
    m7ba_08babba_odBoxOk 7
      ⟨2955, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 7
      48 1
      619 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 7
      48 1
      8 1 (m7ba_08babba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_59 <|
  hr
private theorem m7ba_08babba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 7
      48 1
      619 32 m7ba_08babba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od7_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_08babba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 7
      48 1
      8 1 m7ba_08babba_od7_boxes = true :=
  m7ba_08babba_od7_ok_s0 <|
  m7ba_08babba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
