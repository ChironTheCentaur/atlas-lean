/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207aCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5030, 0.5045] x [1.1775, 1.18375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm207a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207a_od2_0 :
    lm207a_odBoxOk 2 ⟨24, 25, 8, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm207a_od2_1 :
    lm207a_odBoxOk 2 ⟨50, 51, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od2_2 :
    lm207a_odBoxOk 2 ⟨51, 52, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od2_3 :
    lm207a_odBoxOk 2 ⟨104, 105, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od2_4 :
    lm207a_odBoxOk 2 ⟨105, 106, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od2_5 :
    lm207a_odBoxOk 2 ⟨106, 107, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od2_6 :
    lm207a_odBoxOk 2 ⟨107, 108, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od2_7 :
    lm207a_odBoxOk 2 ⟨108, 109, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od2_8 :
    lm207a_odBoxOk 2 ⟨109, 111, 32, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm207a_od2_9 :
    lm207a_odBoxOk 2 ⟨111, 113, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od2_10 :
    lm207a_odBoxOk 2 ⟨113, 114, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_11 :
    lm207a_odBoxOk 2 ⟨57, 58, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_12 :
    lm207a_odBoxOk 2 ⟨58, 59, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_13 :
    lm207a_odBoxOk 2 ⟨59, 60, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_14 :
    lm207a_odBoxOk 2 ⟨60, 61, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_15 :
    lm207a_odBoxOk 2 ⟨61, 62, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_16 :
    lm207a_odBoxOk 2 ⟨62, 63, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_17 :
    lm207a_odBoxOk 2 ⟨63, 64, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_18 :
    lm207a_odBoxOk 2 ⟨64, 65, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_19 :
    lm207a_odBoxOk 2 ⟨65, 67, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_20 :
    lm207a_odBoxOk 2 ⟨67, 69, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_21 :
    lm207a_odBoxOk 2 ⟨69, 70, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_22 :
    lm207a_odBoxOk 2 ⟨70, 71, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_23 :
    lm207a_odBoxOk 2 ⟨71, 72, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_24 :
    lm207a_odBoxOk 2 ⟨72, 73, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_25 :
    lm207a_odBoxOk 2 ⟨73, 74, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_26 :
    lm207a_odBoxOk 2 ⟨74, 75, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_27 :
    lm207a_odBoxOk 2 ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_28 :
    lm207a_odBoxOk 2 ⟨76, 77, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_29 :
    lm207a_odBoxOk 2 ⟨77, 78, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_30 :
    lm207a_odBoxOk 2 ⟨156, 157, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_31 :
    lm207a_odBoxOk 2 ⟨157, 158, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_32 :
    lm207a_odBoxOk 2 ⟨158, 159, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_33 :
    lm207a_odBoxOk 2 ⟨159, 160, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_34 :
    lm207a_odBoxOk 2 ⟨160, 161, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_35 :
    lm207a_odBoxOk 2 ⟨161, 163, 32, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_36 :
    lm207a_odBoxOk 2 ⟨163, 165, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_37 :
    lm207a_odBoxOk 2 ⟨165, 167, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_38 :
    lm207a_odBoxOk 2 ⟨167, 169, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_39 :
    lm207a_odBoxOk 2 ⟨169, 171, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_40 :
    lm207a_odBoxOk 2 ⟨171, 173, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_41 :
    lm207a_odBoxOk 2 ⟨173, 177, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_42 :
    lm207a_odBoxOk 2 ⟨177, 181, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_43 :
    lm207a_odBoxOk 2 ⟨181, 185, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_44 :
    lm207a_odBoxOk 2 ⟨185, 189, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_45 :
    lm207a_odBoxOk 2 ⟨189, 193, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_46 :
    lm207a_odBoxOk 2 ⟨193, 201, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_47 :
    lm207a_odBoxOk 2 ⟨201, 209, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_48 :
    lm207a_odBoxOk 2 ⟨209, 217, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_49 :
    lm207a_odBoxOk 2 ⟨217, 225, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_50 :
    lm207a_odBoxOk 2 ⟨225, 233, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_51 :
    lm207a_odBoxOk 2 ⟨233, 241, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_52 :
    lm207a_odBoxOk 2 ⟨241, 249, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_53 :
    lm207a_odBoxOk 2 ⟨249, 265, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_54 :
    lm207a_odBoxOk 2 ⟨265, 281, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_55 :
    lm207a_odBoxOk 2 ⟨281, 297, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_56 :
    lm207a_odBoxOk 2 ⟨297, 313, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_57 :
    lm207a_odBoxOk 2 ⟨313, 329, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_58 :
    lm207a_odBoxOk 2 ⟨329, 345, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_59 :
    lm207a_odBoxOk 2 ⟨345, 361, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_60 :
    lm207a_odBoxOk 2 ⟨361, 377, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_61 :
    lm207a_odBoxOk 2 ⟨377, 393, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_62 :
    lm207a_odBoxOk 2 ⟨393, 425, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_63 :
    lm207a_odBoxOk 2 ⟨425, 457, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_64 :
    lm207a_odBoxOk 2 ⟨457, 489, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_65 :
    lm207a_odBoxOk 2 ⟨489, 521, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_66 :
    lm207a_odBoxOk 2 ⟨521, 553, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_67 :
    lm207a_odBoxOk 2 ⟨553, 585, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_68 :
    lm207a_odBoxOk 2 ⟨585, 617, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_69 :
    lm207a_odBoxOk 2 ⟨617, 649, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_70 :
    lm207a_odBoxOk 2 ⟨649, 681, 32, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_71 :
    lm207a_odBoxOk 2 ⟨681, 713, 32, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_72 :
    lm207a_odBoxOk 2 ⟨713, 777, 32, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_73 :
    lm207a_odBoxOk 2 ⟨777, 841, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_74 :
    lm207a_odBoxOk 2 ⟨841, 905, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_75 :
    lm207a_odBoxOk 2 ⟨905, 969, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_76 :
    lm207a_odBoxOk 2 ⟨969, 1033, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_77 :
    lm207a_odBoxOk 2 ⟨1033, 1097, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_78 :
    lm207a_odBoxOk 2 ⟨1097, 1161, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_79 :
    lm207a_odBoxOk 2 ⟨2322, 2441, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_80 :
    lm207a_odBoxOk 2 ⟨2441, 2560, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od2_ok_s0 {rest : List OddFastBox}
    (hr :
      checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207a_pPos lm207a_pNeg
      lm207a_pPosCol lm207a_pNegCol 2012 2018 4710 4735 4000 2
      40 1
      361 32 rest = true) :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207a_pPos lm207a_pNeg
      lm207a_pPosCol lm207a_pNegCol 2012 2018 4710 4735 4000 2
      40 1
      3 1 (lm207a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_59 <|
  hr
private theorem lm207a_od2_ok_last :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207a_pPos lm207a_pNeg
      lm207a_pPosCol lm207a_pNegCol 2012 2018 4710 4735 4000 2
      40 1
      361 32 lm207a_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od2_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem lm207a_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207a_pPos lm207a_pNeg
      lm207a_pPosCol lm207a_pNegCol 2012 2018 4710 4735 4000 2
      40 1
      3 1 lm207a_od2_boxes = true :=
  lm207a_od2_ok_s0 <|
  lm207a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
