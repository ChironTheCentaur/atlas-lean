/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5145, 0.5170] x [0.8000, 0.8500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..1]` for `lm6LoB12` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB12_od0_0 :
    lm6LoB12_odBoxOk 0 ⟨24, 25, 8, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_1 :
    lm6LoB12_odBoxOk 0 ⟨25, 26, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_2 :
    lm6LoB12_odBoxOk 0 ⟨13, 14, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_3 :
    lm6LoB12_odBoxOk 0 ⟨14, 15, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_4 :
    lm6LoB12_odBoxOk 0 ⟨15, 16, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_5 :
    lm6LoB12_odBoxOk 0 ⟨16, 17, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_6 :
    lm6LoB12_odBoxOk 0 ⟨17, 18, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_7 :
    lm6LoB12_odBoxOk 0 ⟨18, 19, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_8 :
    lm6LoB12_odBoxOk 0 ⟨19, 20, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_9 :
    lm6LoB12_odBoxOk 0 ⟨20, 21, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_10 :
    lm6LoB12_odBoxOk 0 ⟨21, 22, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_11 :
    lm6LoB12_odBoxOk 0 ⟨22, 23, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_12 :
    lm6LoB12_odBoxOk 0 ⟨23, 25, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_13 :
    lm6LoB12_odBoxOk 0 ⟨25, 27, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_14 :
    lm6LoB12_odBoxOk 0 ⟨27, 29, 4, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_15 :
    lm6LoB12_odBoxOk 0 ⟨29, 31, 4, 13, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_16 :
    lm6LoB12_odBoxOk 0 ⟨31, 35, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_17 :
    lm6LoB12_odBoxOk 0 ⟨35, 39, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_18 :
    lm6LoB12_odBoxOk 0 ⟨39, 43, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_19 :
    lm6LoB12_odBoxOk 0 ⟨43, 47, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_20 :
    lm6LoB12_odBoxOk 0 ⟨47, 55, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_21 :
    lm6LoB12_odBoxOk 0 ⟨55, 63, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_22 :
    lm6LoB12_odBoxOk 0 ⟨63, 71, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od0_23 :
    lm6LoB12_odBoxOk 0 ⟨71, 80, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoB12_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000 0
      20 1 3 1 lm6LoB12_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od0_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_od1_0 :
    lm6LoB12_odBoxOk 1 ⟨32, 33, 16, 18, 10, 5, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_1 :
    lm6LoB12_odBoxOk 1 ⟨33, 34, 16, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_2 :
    lm6LoB12_odBoxOk 1 ⟨34, 35, 16, 18, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_3 :
    lm6LoB12_odBoxOk 1 ⟨35, 36, 16, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_4 :
    lm6LoB12_odBoxOk 1 ⟨36, 37, 16, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_5 :
    lm6LoB12_odBoxOk 1 ⟨37, 38, 16, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_6 :
    lm6LoB12_odBoxOk 1 ⟨38, 39, 16, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_7 :
    lm6LoB12_odBoxOk 1 ⟨39, 40, 16, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_8 :
    lm6LoB12_odBoxOk 1 ⟨40, 41, 16, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_9 :
    lm6LoB12_odBoxOk 1 ⟨41, 42, 16, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_10 :
    lm6LoB12_odBoxOk 1 ⟨42, 43, 16, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_11 :
    lm6LoB12_odBoxOk 1 ⟨43, 44, 16, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_12 :
    lm6LoB12_odBoxOk 1 ⟨44, 45, 16, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_13 :
    lm6LoB12_odBoxOk 1 ⟨45, 46, 16, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_14 :
    lm6LoB12_odBoxOk 1 ⟨46, 47, 16, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_15 :
    lm6LoB12_odBoxOk 1 ⟨47, 48, 16, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_16 :
    lm6LoB12_odBoxOk 1 ⟨48, 49, 16, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_17 :
    lm6LoB12_odBoxOk 1 ⟨49, 50, 16, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_18 :
    lm6LoB12_odBoxOk 1 ⟨25, 26, 8, 17, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_19 :
    lm6LoB12_odBoxOk 1 ⟨26, 27, 8, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_20 :
    lm6LoB12_odBoxOk 1 ⟨27, 28, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_21 :
    lm6LoB12_odBoxOk 1 ⟨28, 29, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_22 :
    lm6LoB12_odBoxOk 1 ⟨29, 30, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_23 :
    lm6LoB12_odBoxOk 1 ⟨30, 31, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_24 :
    lm6LoB12_odBoxOk 1 ⟨31, 32, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_25 :
    lm6LoB12_odBoxOk 1 ⟨16, 17, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_26 :
    lm6LoB12_odBoxOk 1 ⟨17, 18, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_27 :
    lm6LoB12_odBoxOk 1 ⟨18, 19, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_28 :
    lm6LoB12_odBoxOk 1 ⟨19, 20, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_29 :
    lm6LoB12_odBoxOk 1 ⟨10, 11, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_30 :
    lm6LoB12_odBoxOk 1 ⟨11, 12, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_31 :
    lm6LoB12_odBoxOk 1 ⟨12, 13, 2, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_32 :
    lm6LoB12_odBoxOk 1 ⟨13, 14, 2, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_33 :
    lm6LoB12_odBoxOk 1 ⟨7, 8, 1, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_34 :
    lm6LoB12_odBoxOk 1 ⟨8, 9, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_35 :
    lm6LoB12_odBoxOk 1 ⟨9, 10, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_36 :
    lm6LoB12_odBoxOk 1 ⟨10, 11, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_37 :
    lm6LoB12_odBoxOk 1 ⟨11, 12, 1, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_38 :
    lm6LoB12_odBoxOk 1 ⟨12, 14, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_39 :
    lm6LoB12_odBoxOk 1 ⟨14, 16, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_40 :
    lm6LoB12_odBoxOk 1 ⟨16, 18, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od1_41 :
    lm6LoB12_odBoxOk 1 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoB12_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000 1
      20 1 2 1 lm6LoB12_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od1_41 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
