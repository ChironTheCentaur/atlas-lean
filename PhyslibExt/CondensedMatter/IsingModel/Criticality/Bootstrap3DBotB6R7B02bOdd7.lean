/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B02bCore

/-!
# Mixed Odd Chunk 7 for `[0.518225,0.5184]x[1.39985,1.399915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r7b_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_02b_od7_0 :
    b6r7b_02b_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_1 :
    b6r7b_02b_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_2 :
    b6r7b_02b_odBoxOk 7
      ⟨66, 67, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_3 :
    b6r7b_02b_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_4 :
    b6r7b_02b_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_5 :
    b6r7b_02b_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_6 :
    b6r7b_02b_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_7 :
    b6r7b_02b_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_8 :
    b6r7b_02b_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_9 :
    b6r7b_02b_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_10 :
    b6r7b_02b_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_11 :
    b6r7b_02b_odBoxOk 7
      ⟨280, 281, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_12 :
    b6r7b_02b_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_13 :
    b6r7b_02b_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_14 :
    b6r7b_02b_odBoxOk 7
      ⟨1128, 1129, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_15 :
    b6r7b_02b_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_16 :
    b6r7b_02b_odBoxOk 7
      ⟨1130, 1131, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_17 :
    b6r7b_02b_odBoxOk 7
      ⟨1131, 1132, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_18 :
    b6r7b_02b_odBoxOk 7
      ⟨1132, 1133, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_19 :
    b6r7b_02b_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_20 :
    b6r7b_02b_odBoxOk 7
      ⟨567, 568, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_21 :
    b6r7b_02b_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_22 :
    b6r7b_02b_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_23 :
    b6r7b_02b_odBoxOk 7
      ⟨285, 286, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_24 :
    b6r7b_02b_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_25 :
    b6r7b_02b_odBoxOk 7
      ⟨287, 288, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_26 :
    b6r7b_02b_odBoxOk 7
      ⟨144, 145, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_27 :
    b6r7b_02b_odBoxOk 7
      ⟨145, 146, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_28 :
    b6r7b_02b_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_29 :
    b6r7b_02b_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_30 :
    b6r7b_02b_odBoxOk 7
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_31 :
    b6r7b_02b_odBoxOk 7
      ⟨149, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_32 :
    b6r7b_02b_odBoxOk 7
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_33 :
    b6r7b_02b_odBoxOk 7
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_34 :
    b6r7b_02b_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_35 :
    b6r7b_02b_odBoxOk 7
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_36 :
    b6r7b_02b_odBoxOk 7
      ⟨159, 161, 16, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_37 :
    b6r7b_02b_odBoxOk 7
      ⟨161, 165, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_38 :
    b6r7b_02b_odBoxOk 7
      ⟨165, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_39 :
    b6r7b_02b_odBoxOk 7
      ⟨169, 173, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_40 :
    b6r7b_02b_odBoxOk 7
      ⟨173, 177, 16, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_41 :
    b6r7b_02b_odBoxOk 7
      ⟨177, 181, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_42 :
    b6r7b_02b_odBoxOk 7
      ⟨181, 185, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_43 :
    b6r7b_02b_odBoxOk 7
      ⟨185, 189, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_44 :
    b6r7b_02b_odBoxOk 7
      ⟨189, 193, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_45 :
    b6r7b_02b_odBoxOk 7
      ⟨193, 197, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_46 :
    b6r7b_02b_odBoxOk 7
      ⟨197, 201, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_47 :
    b6r7b_02b_odBoxOk 7
      ⟨201, 209, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_48 :
    b6r7b_02b_odBoxOk 7
      ⟨209, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_49 :
    b6r7b_02b_odBoxOk 7
      ⟨217, 225, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_50 :
    b6r7b_02b_odBoxOk 7
      ⟨225, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_51 :
    b6r7b_02b_odBoxOk 7
      ⟨233, 241, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_52 :
    b6r7b_02b_odBoxOk 7
      ⟨241, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_53 :
    b6r7b_02b_odBoxOk 7
      ⟨249, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_54 :
    b6r7b_02b_odBoxOk 7
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_55 :
    b6r7b_02b_odBoxOk 7
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_56 :
    b6r7b_02b_odBoxOk 7
      ⟨273, 281, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_57 :
    b6r7b_02b_odBoxOk 7
      ⟨281, 289, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_58 :
    b6r7b_02b_odBoxOk 7
      ⟨289, 297, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_59 :
    b6r7b_02b_odBoxOk 7
      ⟨297, 305, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_60 :
    b6r7b_02b_odBoxOk 7
      ⟨305, 313, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_61 :
    b6r7b_02b_odBoxOk 7
      ⟨313, 329, 16, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_62 :
    b6r7b_02b_odBoxOk 7
      ⟨329, 345, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_63 :
    b6r7b_02b_odBoxOk 7
      ⟨345, 361, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_64 :
    b6r7b_02b_odBoxOk 7
      ⟨361, 377, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_65 :
    b6r7b_02b_odBoxOk 7
      ⟨377, 393, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_66 :
    b6r7b_02b_odBoxOk 7
      ⟨393, 409, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_67 :
    b6r7b_02b_odBoxOk 7
      ⟨409, 425, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_68 :
    b6r7b_02b_odBoxOk 7
      ⟨425, 441, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_69 :
    b6r7b_02b_odBoxOk 7
      ⟨441, 457, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_70 :
    b6r7b_02b_odBoxOk 7
      ⟨457, 473, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_71 :
    b6r7b_02b_odBoxOk 7
      ⟨473, 489, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_72 :
    b6r7b_02b_odBoxOk 7
      ⟨489, 505, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_73 :
    b6r7b_02b_odBoxOk 7
      ⟨505, 521, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_74 :
    b6r7b_02b_odBoxOk 7
      ⟨521, 553, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_75 :
    b6r7b_02b_odBoxOk 7
      ⟨553, 585, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_76 :
    b6r7b_02b_odBoxOk 7
      ⟨585, 617, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_77 :
    b6r7b_02b_odBoxOk 7
      ⟨617, 649, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_78 :
    b6r7b_02b_odBoxOk 7
      ⟨649, 681, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_79 :
    b6r7b_02b_odBoxOk 7
      ⟨681, 713, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_80 :
    b6r7b_02b_odBoxOk 7
      ⟨1426, 1481, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_81 :
    b6r7b_02b_odBoxOk 7
      ⟨1481, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 7
      48 1
      305 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 7
      48 1
      8 1 (b6r7b_02b_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_59 <|
  hr
private theorem b6r7b_02b_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 7
      48 1
      305 16 b6r7b_02b_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od7_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r7b_02b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 7
      48 1
      8 1 b6r7b_02b_od7_boxes = true :=
  b6r7b_02b_od7_ok_s0 <|
  b6r7b_02b_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
