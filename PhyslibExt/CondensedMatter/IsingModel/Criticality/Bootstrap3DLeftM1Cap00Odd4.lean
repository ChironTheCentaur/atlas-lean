/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap00Core

/-!
# Mixed Odd Continuum Chunk 4 for `[0.501875, 0.5030] x [1.0900, 1.0975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm1Cap00` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap00_od4_0 :
    lm1Cap00_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_1 :
    lm1Cap00_odBoxOk 4 ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_2 :
    lm1Cap00_odBoxOk 4 ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_3 :
    lm1Cap00_odBoxOk 4 ⟨43, 44, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_4 :
    lm1Cap00_odBoxOk 4 ⟨88, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_5 :
    lm1Cap00_odBoxOk 4 ⟨89, 90, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_6 :
    lm1Cap00_odBoxOk 4 ⟨90, 91, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_7 :
    lm1Cap00_odBoxOk 4 ⟨91, 92, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_8 :
    lm1Cap00_odBoxOk 4 ⟨92, 93, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_9 :
    lm1Cap00_odBoxOk 4 ⟨93, 94, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_10 :
    lm1Cap00_odBoxOk 4 ⟨94, 95, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_11 :
    lm1Cap00_odBoxOk 4 ⟨95, 96, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_12 :
    lm1Cap00_odBoxOk 4 ⟨48, 49, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_13 :
    lm1Cap00_odBoxOk 4 ⟨49, 50, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_14 :
    lm1Cap00_odBoxOk 4 ⟨50, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_15 :
    lm1Cap00_odBoxOk 4 ⟨51, 52, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_16 :
    lm1Cap00_odBoxOk 4 ⟨26, 27, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_17 :
    lm1Cap00_odBoxOk 4 ⟨27, 28, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_18 :
    lm1Cap00_odBoxOk 4 ⟨28, 29, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_19 :
    lm1Cap00_odBoxOk 4 ⟨29, 30, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_20 :
    lm1Cap00_odBoxOk 4 ⟨30, 31, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_21 :
    lm1Cap00_odBoxOk 4 ⟨31, 32, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_22 :
    lm1Cap00_odBoxOk 4 ⟨16, 17, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_23 :
    lm1Cap00_odBoxOk 4 ⟨17, 18, 2, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_24 :
    lm1Cap00_odBoxOk 4 ⟨18, 19, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_25 :
    lm1Cap00_odBoxOk 4 ⟨19, 20, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_26 :
    lm1Cap00_odBoxOk 4 ⟨20, 21, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_27 :
    lm1Cap00_odBoxOk 4 ⟨21, 22, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_28 :
    lm1Cap00_odBoxOk 4 ⟨22, 23, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_29 :
    lm1Cap00_odBoxOk 4 ⟨23, 25, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_30 :
    lm1Cap00_odBoxOk 4 ⟨25, 27, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_31 :
    lm1Cap00_odBoxOk 4 ⟨27, 29, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_32 :
    lm1Cap00_odBoxOk 4 ⟨29, 31, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_33 :
    lm1Cap00_odBoxOk 4 ⟨31, 33, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_34 :
    lm1Cap00_odBoxOk 4 ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_35 :
    lm1Cap00_odBoxOk 4 ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_36 :
    lm1Cap00_odBoxOk 4 ⟨37, 39, 2, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_37 :
    lm1Cap00_odBoxOk 4 ⟨39, 41, 2, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_38 :
    lm1Cap00_odBoxOk 4 ⟨41, 45, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_39 :
    lm1Cap00_odBoxOk 4 ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_40 :
    lm1Cap00_odBoxOk 4 ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_41 :
    lm1Cap00_odBoxOk 4 ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_42 :
    lm1Cap00_odBoxOk 4 ⟨57, 61, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_43 :
    lm1Cap00_odBoxOk 4 ⟨61, 65, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_44 :
    lm1Cap00_odBoxOk 4 ⟨65, 69, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_45 :
    lm1Cap00_odBoxOk 4 ⟨69, 73, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap00_od4_46 :
    lm1Cap00_odBoxOk 4 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap00_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap00_pPos lm1Cap00_pNeg
      lm1Cap00_pPosCol lm1Cap00_pNegCol 4015 4024 8720 8780 8000 4
      40 1 5 1 lm1Cap00_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap00_od4_46 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
