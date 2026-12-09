/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bCore

/-!
# Mixed Odd Continuum Chunk 3 for `[0.5045, 0.5060] x [1.09625, 1.1025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `lm210b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210b_od3_0 :
    lm210b_odBoxOk 3 ⟨64, 65, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od3_1 :
    lm210b_odBoxOk 3 ⟨65, 66, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od3_2 :
    lm210b_odBoxOk 3 ⟨66, 67, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od3_3 :
    lm210b_odBoxOk 3 ⟨67, 68, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od3_4 :
    lm210b_odBoxOk 3 ⟨68, 69, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od3_5 :
    lm210b_odBoxOk 3 ⟨69, 70, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od3_6 :
    lm210b_odBoxOk 3 ⟨70, 71, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od3_7 :
    lm210b_odBoxOk 3 ⟨71, 72, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od3_8 :
    lm210b_odBoxOk 3 ⟨72, 73, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_9 :
    lm210b_odBoxOk 3 ⟨73, 74, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_10 :
    lm210b_odBoxOk 3 ⟨74, 75, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_11 :
    lm210b_odBoxOk 3 ⟨75, 76, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_12 :
    lm210b_odBoxOk 3 ⟨38, 39, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_13 :
    lm210b_odBoxOk 3 ⟨39, 40, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_14 :
    lm210b_odBoxOk 3 ⟨40, 41, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_15 :
    lm210b_odBoxOk 3 ⟨41, 42, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_16 :
    lm210b_odBoxOk 3 ⟨42, 43, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_17 :
    lm210b_odBoxOk 3 ⟨43, 44, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_18 :
    lm210b_odBoxOk 3 ⟨22, 23, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_19 :
    lm210b_odBoxOk 3 ⟨23, 24, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_20 :
    lm210b_odBoxOk 3 ⟨24, 25, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_21 :
    lm210b_odBoxOk 3 ⟨25, 26, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_22 :
    lm210b_odBoxOk 3 ⟨26, 27, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_23 :
    lm210b_odBoxOk 3 ⟨27, 28, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_24 :
    lm210b_odBoxOk 3 ⟨28, 29, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_25 :
    lm210b_odBoxOk 3 ⟨29, 30, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_26 :
    lm210b_odBoxOk 3 ⟨30, 31, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_27 :
    lm210b_odBoxOk 3 ⟨31, 32, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_28 :
    lm210b_odBoxOk 3 ⟨32, 33, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_29 :
    lm210b_odBoxOk 3 ⟨33, 34, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_30 :
    lm210b_odBoxOk 3 ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_31 :
    lm210b_odBoxOk 3 ⟨35, 36, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_32 :
    lm210b_odBoxOk 3 ⟨36, 37, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_33 :
    lm210b_odBoxOk 3 ⟨37, 38, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_34 :
    lm210b_odBoxOk 3 ⟨19, 20, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_35 :
    lm210b_odBoxOk 3 ⟨20, 21, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_36 :
    lm210b_odBoxOk 3 ⟨21, 22, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_37 :
    lm210b_odBoxOk 3 ⟨22, 23, 2, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_38 :
    lm210b_odBoxOk 3 ⟨23, 24, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_39 :
    lm210b_odBoxOk 3 ⟨24, 25, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_40 :
    lm210b_odBoxOk 3 ⟨25, 27, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_41 :
    lm210b_odBoxOk 3 ⟨27, 29, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_42 :
    lm210b_odBoxOk 3 ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_43 :
    lm210b_odBoxOk 3 ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_44 :
    lm210b_odBoxOk 3 ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_45 :
    lm210b_odBoxOk 3 ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_46 :
    lm210b_odBoxOk 3 ⟨37, 41, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_47 :
    lm210b_odBoxOk 3 ⟨41, 45, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_48 :
    lm210b_odBoxOk 3 ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_49 :
    lm210b_odBoxOk 3 ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_50 :
    lm210b_odBoxOk 3 ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_51 :
    lm210b_odBoxOk 3 ⟨57, 61, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_52 :
    lm210b_odBoxOk 3 ⟨61, 65, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_53 :
    lm210b_odBoxOk 3 ⟨65, 73, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od3_54 :
    lm210b_odBoxOk 3 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm210b_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_pPos lm210b_pNeg
      lm210b_pPosCol lm210b_pNegCol 2018 2024 4385 4410 4000 3
      40 1 4 1 lm210b_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od3_54 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
