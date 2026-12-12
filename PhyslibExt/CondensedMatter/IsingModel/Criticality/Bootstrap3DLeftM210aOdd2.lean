/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210aCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5045, 0.5060] x [1.0900, 1.09625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm210a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210a_od2_0 :
    lm210a_odBoxOk 2 ⟨24, 25, 8, 37, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm210a_od2_1 :
    lm210a_odBoxOk 2 ⟨50, 51, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210a_od2_2 :
    lm210a_odBoxOk 2 ⟨51, 52, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm210a_od2_3 :
    lm210a_odBoxOk 2 ⟨52, 53, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm210a_od2_4 :
    lm210a_odBoxOk 2 ⟨53, 54, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm210a_od2_5 :
    lm210a_odBoxOk 2 ⟨54, 55, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm210a_od2_6 :
    lm210a_odBoxOk 2 ⟨55, 56, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm210a_od2_7 :
    lm210a_odBoxOk 2 ⟨56, 57, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_8 :
    lm210a_odBoxOk 2 ⟨57, 58, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_9 :
    lm210a_odBoxOk 2 ⟨58, 59, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_10 :
    lm210a_odBoxOk 2 ⟨59, 60, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_11 :
    lm210a_odBoxOk 2 ⟨60, 61, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_12 :
    lm210a_odBoxOk 2 ⟨61, 62, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_13 :
    lm210a_odBoxOk 2 ⟨62, 63, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_14 :
    lm210a_odBoxOk 2 ⟨63, 64, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_15 :
    lm210a_odBoxOk 2 ⟨32, 33, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_16 :
    lm210a_odBoxOk 2 ⟨33, 34, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_17 :
    lm210a_odBoxOk 2 ⟨34, 35, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_18 :
    lm210a_odBoxOk 2 ⟨70, 71, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_19 :
    lm210a_odBoxOk 2 ⟨71, 72, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_20 :
    lm210a_odBoxOk 2 ⟨72, 73, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_21 :
    lm210a_odBoxOk 2 ⟨73, 74, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_22 :
    lm210a_odBoxOk 2 ⟨74, 75, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_23 :
    lm210a_odBoxOk 2 ⟨75, 76, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_24 :
    lm210a_odBoxOk 2 ⟨76, 77, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_25 :
    lm210a_odBoxOk 2 ⟨77, 78, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_26 :
    lm210a_odBoxOk 2 ⟨39, 40, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_27 :
    lm210a_odBoxOk 2 ⟨40, 41, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_28 :
    lm210a_odBoxOk 2 ⟨41, 42, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_29 :
    lm210a_odBoxOk 2 ⟨42, 43, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_30 :
    lm210a_odBoxOk 2 ⟨43, 44, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_31 :
    lm210a_odBoxOk 2 ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_32 :
    lm210a_odBoxOk 2 ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_33 :
    lm210a_odBoxOk 2 ⟨46, 47, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_34 :
    lm210a_odBoxOk 2 ⟨47, 49, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_35 :
    lm210a_odBoxOk 2 ⟨49, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_36 :
    lm210a_odBoxOk 2 ⟨51, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_37 :
    lm210a_odBoxOk 2 ⟨53, 55, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_38 :
    lm210a_odBoxOk 2 ⟨55, 57, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_39 :
    lm210a_odBoxOk 2 ⟨57, 59, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_40 :
    lm210a_odBoxOk 2 ⟨59, 61, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_41 :
    lm210a_odBoxOk 2 ⟨61, 65, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_42 :
    lm210a_odBoxOk 2 ⟨65, 69, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_43 :
    lm210a_odBoxOk 2 ⟨69, 73, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_44 :
    lm210a_odBoxOk 2 ⟨73, 77, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_45 :
    lm210a_odBoxOk 2 ⟨77, 81, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_46 :
    lm210a_odBoxOk 2 ⟨81, 85, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_47 :
    lm210a_odBoxOk 2 ⟨85, 89, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_48 :
    lm210a_odBoxOk 2 ⟨89, 93, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_49 :
    lm210a_odBoxOk 2 ⟨93, 97, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_50 :
    lm210a_odBoxOk 2 ⟨97, 105, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_51 :
    lm210a_odBoxOk 2 ⟨105, 113, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_52 :
    lm210a_odBoxOk 2 ⟨113, 121, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_53 :
    lm210a_odBoxOk 2 ⟨121, 129, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_54 :
    lm210a_odBoxOk 2 ⟨129, 137, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_55 :
    lm210a_odBoxOk 2 ⟨137, 145, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_56 :
    lm210a_odBoxOk 2 ⟨145, 153, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_57 :
    lm210a_odBoxOk 2 ⟨153, 161, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_58 :
    lm210a_odBoxOk 2 ⟨161, 169, 8, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_59 :
    lm210a_odBoxOk 2 ⟨169, 177, 8, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_60 :
    lm210a_odBoxOk 2 ⟨177, 193, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_61 :
    lm210a_odBoxOk 2 ⟨193, 209, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_62 :
    lm210a_odBoxOk 2 ⟨209, 225, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_63 :
    lm210a_odBoxOk 2 ⟨225, 241, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_64 :
    lm210a_odBoxOk 2 ⟨241, 257, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_65 :
    lm210a_odBoxOk 2 ⟨257, 273, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_66 :
    lm210a_odBoxOk 2 ⟨273, 289, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_67 :
    lm210a_odBoxOk 2 ⟨578, 609, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od2_68 :
    lm210a_odBoxOk 2 ⟨609, 640, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm210a_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_pPos lm210a_pNeg
      lm210a_pPosCol lm210a_pNegCol 2018 2024 4360 4385 4000 2
      40 1 3 1 lm210a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od2_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
