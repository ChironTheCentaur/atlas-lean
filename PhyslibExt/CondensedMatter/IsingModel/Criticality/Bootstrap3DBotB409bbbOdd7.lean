/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409bbbCore

/-!
# Mixed Odd Chunk 7 for `[0.5177,0.5184]x[1.36875,1.37]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b4_09bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_09bbb_od7_0 :
    b4_09bbb_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_1 :
    b4_09bbb_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_2 :
    b4_09bbb_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_3 :
    b4_09bbb_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_4 :
    b4_09bbb_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_5 :
    b4_09bbb_odBoxOk 7
      ⟨133, 134, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_6 :
    b4_09bbb_odBoxOk 7
      ⟨268, 269, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_7 :
    b4_09bbb_odBoxOk 7
      ⟨269, 270, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_8 :
    b4_09bbb_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_9 :
    b4_09bbb_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_10 :
    b4_09bbb_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_11 :
    b4_09bbb_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_12 :
    b4_09bbb_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_13 :
    b4_09bbb_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_14 :
    b4_09bbb_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_15 :
    b4_09bbb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_16 :
    b4_09bbb_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_17 :
    b4_09bbb_odBoxOk 7
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_18 :
    b4_09bbb_odBoxOk 7
      ⟨280, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_19 :
    b4_09bbb_odBoxOk 7
      ⟨281, 283, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_20 :
    b4_09bbb_odBoxOk 7
      ⟨283, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_21 :
    b4_09bbb_odBoxOk 7
      ⟨285, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_22 :
    b4_09bbb_odBoxOk 7
      ⟨287, 289, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_23 :
    b4_09bbb_odBoxOk 7
      ⟨289, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_24 :
    b4_09bbb_odBoxOk 7
      ⟨291, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_25 :
    b4_09bbb_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_26 :
    b4_09bbb_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_27 :
    b4_09bbb_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_28 :
    b4_09bbb_odBoxOk 7
      ⟨299, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_29 :
    b4_09bbb_odBoxOk 7
      ⟨301, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_30 :
    b4_09bbb_odBoxOk 7
      ⟨303, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_31 :
    b4_09bbb_odBoxOk 7
      ⟨305, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_32 :
    b4_09bbb_odBoxOk 7
      ⟨307, 311, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_33 :
    b4_09bbb_odBoxOk 7
      ⟨311, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_34 :
    b4_09bbb_odBoxOk 7
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_35 :
    b4_09bbb_odBoxOk 7
      ⟨319, 323, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_36 :
    b4_09bbb_odBoxOk 7
      ⟨323, 327, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_37 :
    b4_09bbb_odBoxOk 7
      ⟨327, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_38 :
    b4_09bbb_odBoxOk 7
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_39 :
    b4_09bbb_odBoxOk 7
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_40 :
    b4_09bbb_odBoxOk 7
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_41 :
    b4_09bbb_odBoxOk 7
      ⟨343, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_42 :
    b4_09bbb_odBoxOk 7
      ⟨347, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_43 :
    b4_09bbb_odBoxOk 7
      ⟨351, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_44 :
    b4_09bbb_odBoxOk 7
      ⟨355, 359, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_45 :
    b4_09bbb_odBoxOk 7
      ⟨359, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_46 :
    b4_09bbb_odBoxOk 7
      ⟨363, 371, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_47 :
    b4_09bbb_odBoxOk 7
      ⟨371, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_48 :
    b4_09bbb_odBoxOk 7
      ⟨379, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_49 :
    b4_09bbb_odBoxOk 7
      ⟨387, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_50 :
    b4_09bbb_odBoxOk 7
      ⟨395, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_51 :
    b4_09bbb_odBoxOk 7
      ⟨403, 411, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_52 :
    b4_09bbb_odBoxOk 7
      ⟨411, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_53 :
    b4_09bbb_odBoxOk 7
      ⟨419, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_54 :
    b4_09bbb_odBoxOk 7
      ⟨427, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_55 :
    b4_09bbb_odBoxOk 7
      ⟨435, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_56 :
    b4_09bbb_odBoxOk 7
      ⟨443, 451, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_57 :
    b4_09bbb_odBoxOk 7
      ⟨451, 459, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_58 :
    b4_09bbb_odBoxOk 7
      ⟨459, 475, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_59 :
    b4_09bbb_odBoxOk 7
      ⟨475, 491, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_60 :
    b4_09bbb_odBoxOk 7
      ⟨491, 507, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_61 :
    b4_09bbb_odBoxOk 7
      ⟨507, 523, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_62 :
    b4_09bbb_odBoxOk 7
      ⟨523, 539, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_63 :
    b4_09bbb_odBoxOk 7
      ⟨539, 555, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_64 :
    b4_09bbb_odBoxOk 7
      ⟨555, 571, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_65 :
    b4_09bbb_odBoxOk 7
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_66 :
    b4_09bbb_odBoxOk 7
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_67 :
    b4_09bbb_odBoxOk 7
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_68 :
    b4_09bbb_odBoxOk 7
      ⟨619, 651, 32, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_69 :
    b4_09bbb_odBoxOk 7
      ⟨651, 683, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_70 :
    b4_09bbb_odBoxOk 7
      ⟨683, 715, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_71 :
    b4_09bbb_odBoxOk 7
      ⟨715, 747, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_72 :
    b4_09bbb_odBoxOk 7
      ⟨747, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_73 :
    b4_09bbb_odBoxOk 7
      ⟨779, 811, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_74 :
    b4_09bbb_odBoxOk 7
      ⟨811, 843, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_75 :
    b4_09bbb_odBoxOk 7
      ⟨843, 875, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_76 :
    b4_09bbb_odBoxOk 7
      ⟨875, 907, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_77 :
    b4_09bbb_odBoxOk 7
      ⟨907, 971, 32, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_78 :
    b4_09bbb_odBoxOk 7
      ⟨971, 1035, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_79 :
    b4_09bbb_odBoxOk 7
      ⟨1035, 1099, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_80 :
    b4_09bbb_odBoxOk 7
      ⟨1099, 1163, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_81 :
    b4_09bbb_odBoxOk 7
      ⟨1163, 1227, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_82 :
    b4_09bbb_odBoxOk 7
      ⟨1227, 1291, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_83 :
    b4_09bbb_odBoxOk 7
      ⟨1291, 1355, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_84 :
    b4_09bbb_odBoxOk 7
      ⟨1355, 1419, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_85 :
    b4_09bbb_odBoxOk 7
      ⟨1419, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bbb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_pPos b4_09bbb_pNeg b4_09bbb_pPosCol b4_09bbb_pNegCol
      10354 10368 27375 27400 20000 7
      48 1
      491 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_pPos b4_09bbb_pNeg b4_09bbb_pPosCol b4_09bbb_pNegCol
      10354 10368 27375 27400 20000 7
      48 1
      8 1 (b4_09bbb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_59 <|
  hr
private theorem b4_09bbb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_pPos b4_09bbb_pNeg b4_09bbb_pPosCol b4_09bbb_pNegCol
      10354 10368 27375 27400 20000 7
      48 1
      491 32 b4_09bbb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_od7_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_09bbb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_pPos b4_09bbb_pNeg b4_09bbb_pPosCol b4_09bbb_pNegCol
      10354 10368 27375 27400 20000 7
      48 1
      8 1 b4_09bbb_od7_boxes = true :=
  b4_09bbb_od7_ok_s0 <|
  b4_09bbb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
