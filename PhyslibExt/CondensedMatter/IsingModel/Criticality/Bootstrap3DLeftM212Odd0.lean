/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM212Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5045, 0.5060] x [1.1150, 1.1275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `lm212` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm212_od0_0 :
    lm212_odBoxOk 0 ⟨12, 13, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_1 :
    lm212_odBoxOk 0 ⟨13, 14, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_2 :
    lm212_odBoxOk 0 ⟨14, 15, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_3 :
    lm212_odBoxOk 0 ⟨15, 16, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_4 :
    lm212_odBoxOk 0 ⟨16, 17, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_5 :
    lm212_odBoxOk 0 ⟨17, 18, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_6 :
    lm212_odBoxOk 0 ⟨18, 19, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_7 :
    lm212_odBoxOk 0 ⟨19, 20, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_8 :
    lm212_odBoxOk 0 ⟨20, 21, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_9 :
    lm212_odBoxOk 0 ⟨21, 22, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_10 :
    lm212_odBoxOk 0 ⟨22, 23, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_11 :
    lm212_odBoxOk 0 ⟨23, 24, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_12 :
    lm212_odBoxOk 0 ⟨24, 25, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_13 :
    lm212_odBoxOk 0 ⟨25, 26, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_14 :
    lm212_odBoxOk 0 ⟨26, 27, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_15 :
    lm212_odBoxOk 0 ⟨27, 28, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_16 :
    lm212_odBoxOk 0 ⟨28, 29, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_17 :
    lm212_odBoxOk 0 ⟨29, 31, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_18 :
    lm212_odBoxOk 0 ⟨31, 33, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_19 :
    lm212_odBoxOk 0 ⟨33, 35, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_20 :
    lm212_odBoxOk 0 ⟨35, 37, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_21 :
    lm212_odBoxOk 0 ⟨37, 39, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_22 :
    lm212_odBoxOk 0 ⟨39, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_23 :
    lm212_odBoxOk 0 ⟨41, 43, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_24 :
    lm212_odBoxOk 0 ⟨43, 45, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_25 :
    lm212_odBoxOk 0 ⟨45, 47, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_26 :
    lm212_odBoxOk 0 ⟨47, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_27 :
    lm212_odBoxOk 0 ⟨49, 53, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_28 :
    lm212_odBoxOk 0 ⟨53, 57, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_29 :
    lm212_odBoxOk 0 ⟨57, 61, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_30 :
    lm212_odBoxOk 0 ⟨61, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_31 :
    lm212_odBoxOk 0 ⟨65, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_32 :
    lm212_odBoxOk 0 ⟨69, 73, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_33 :
    lm212_odBoxOk 0 ⟨73, 77, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_34 :
    lm212_odBoxOk 0 ⟨77, 81, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_35 :
    lm212_odBoxOk 0 ⟨81, 85, 4, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_36 :
    lm212_odBoxOk 0 ⟨85, 89, 4, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_37 :
    lm212_odBoxOk 0 ⟨89, 97, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_38 :
    lm212_odBoxOk 0 ⟨97, 105, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_39 :
    lm212_odBoxOk 0 ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_40 :
    lm212_odBoxOk 0 ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_41 :
    lm212_odBoxOk 0 ⟨121, 129, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_42 :
    lm212_odBoxOk 0 ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_43 :
    lm212_odBoxOk 0 ⟨137, 145, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_44 :
    lm212_odBoxOk 0 ⟨290, 305, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od0_45 :
    lm212_odBoxOk 0 ⟨305, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm212_od0_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm212_pPos lm212_pNeg
      lm212_pPosCol lm212_pNegCol 1009 1012 2230 2255 2000 0
      40 1 3 1 lm212_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od0_45 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
