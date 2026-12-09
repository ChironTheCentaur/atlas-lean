/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210aCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5045, 0.5060] x [1.0900, 1.09625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `lm210a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210a_od0_0 :
    lm210a_odBoxOk 0 ⟨12, 13, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_1 :
    lm210a_odBoxOk 0 ⟨13, 14, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_2 :
    lm210a_odBoxOk 0 ⟨14, 15, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_3 :
    lm210a_odBoxOk 0 ⟨15, 16, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_4 :
    lm210a_odBoxOk 0 ⟨16, 17, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_5 :
    lm210a_odBoxOk 0 ⟨17, 18, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_6 :
    lm210a_odBoxOk 0 ⟨18, 19, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_7 :
    lm210a_odBoxOk 0 ⟨19, 20, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_8 :
    lm210a_odBoxOk 0 ⟨20, 21, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_9 :
    lm210a_odBoxOk 0 ⟨21, 22, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_10 :
    lm210a_odBoxOk 0 ⟨22, 23, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_11 :
    lm210a_odBoxOk 0 ⟨23, 24, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_12 :
    lm210a_odBoxOk 0 ⟨24, 25, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_13 :
    lm210a_odBoxOk 0 ⟨25, 26, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_14 :
    lm210a_odBoxOk 0 ⟨26, 27, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_15 :
    lm210a_odBoxOk 0 ⟨27, 28, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_16 :
    lm210a_odBoxOk 0 ⟨28, 29, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_17 :
    lm210a_odBoxOk 0 ⟨29, 31, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_18 :
    lm210a_odBoxOk 0 ⟨31, 33, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_19 :
    lm210a_odBoxOk 0 ⟨33, 35, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_20 :
    lm210a_odBoxOk 0 ⟨35, 37, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_21 :
    lm210a_odBoxOk 0 ⟨37, 39, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_22 :
    lm210a_odBoxOk 0 ⟨39, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_23 :
    lm210a_odBoxOk 0 ⟨41, 43, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_24 :
    lm210a_odBoxOk 0 ⟨43, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_25 :
    lm210a_odBoxOk 0 ⟨45, 47, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_26 :
    lm210a_odBoxOk 0 ⟨47, 51, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_27 :
    lm210a_odBoxOk 0 ⟨51, 55, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_28 :
    lm210a_odBoxOk 0 ⟨55, 59, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_29 :
    lm210a_odBoxOk 0 ⟨59, 63, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_30 :
    lm210a_odBoxOk 0 ⟨63, 67, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_31 :
    lm210a_odBoxOk 0 ⟨67, 71, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_32 :
    lm210a_odBoxOk 0 ⟨71, 75, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_33 :
    lm210a_odBoxOk 0 ⟨75, 79, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_34 :
    lm210a_odBoxOk 0 ⟨79, 83, 4, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_35 :
    lm210a_odBoxOk 0 ⟨83, 87, 4, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_36 :
    lm210a_odBoxOk 0 ⟨87, 95, 4, 19, 11, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_37 :
    lm210a_odBoxOk 0 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_38 :
    lm210a_odBoxOk 0 ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_39 :
    lm210a_odBoxOk 0 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_40 :
    lm210a_odBoxOk 0 ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_41 :
    lm210a_odBoxOk 0 ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_42 :
    lm210a_odBoxOk 0 ⟨135, 143, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_43 :
    lm210a_odBoxOk 0 ⟨143, 151, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od0_44 :
    lm210a_odBoxOk 0 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm210a_od0_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_pPos lm210a_pNeg
      lm210a_pPosCol lm210a_pNegCol 2018 2024 4360 4385 4000 0
      40 1 3 1 lm210a_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od0_44 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
