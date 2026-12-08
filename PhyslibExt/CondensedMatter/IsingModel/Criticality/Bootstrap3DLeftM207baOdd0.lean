/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207baCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5030, 0.5045] x [1.18375, 1.186875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `lm207ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207ba_od0_0 :
    lm207ba_odBoxOk 0 ⟨24, 25, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_1 :
    lm207ba_odBoxOk 0 ⟨25, 27, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_2 :
    lm207ba_odBoxOk 0 ⟨27, 29, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_3 :
    lm207ba_odBoxOk 0 ⟨29, 31, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_4 :
    lm207ba_odBoxOk 0 ⟨31, 33, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_5 :
    lm207ba_odBoxOk 0 ⟨33, 35, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_6 :
    lm207ba_odBoxOk 0 ⟨35, 37, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_7 :
    lm207ba_odBoxOk 0 ⟨37, 39, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_8 :
    lm207ba_odBoxOk 0 ⟨39, 41, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_9 :
    lm207ba_odBoxOk 0 ⟨41, 43, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_10 :
    lm207ba_odBoxOk 0 ⟨43, 45, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_11 :
    lm207ba_odBoxOk 0 ⟨45, 47, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_12 :
    lm207ba_odBoxOk 0 ⟨47, 49, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_13 :
    lm207ba_odBoxOk 0 ⟨49, 51, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_14 :
    lm207ba_odBoxOk 0 ⟨51, 53, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_15 :
    lm207ba_odBoxOk 0 ⟨53, 55, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_16 :
    lm207ba_odBoxOk 0 ⟨55, 57, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_17 :
    lm207ba_odBoxOk 0 ⟨57, 59, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_18 :
    lm207ba_odBoxOk 0 ⟨59, 61, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_19 :
    lm207ba_odBoxOk 0 ⟨61, 65, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_20 :
    lm207ba_odBoxOk 0 ⟨65, 69, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_21 :
    lm207ba_odBoxOk 0 ⟨69, 73, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_22 :
    lm207ba_odBoxOk 0 ⟨73, 77, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_23 :
    lm207ba_odBoxOk 0 ⟨77, 81, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_24 :
    lm207ba_odBoxOk 0 ⟨81, 85, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_25 :
    lm207ba_odBoxOk 0 ⟨85, 89, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_26 :
    lm207ba_odBoxOk 0 ⟨89, 93, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_27 :
    lm207ba_odBoxOk 0 ⟨93, 97, 8, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_28 :
    lm207ba_odBoxOk 0 ⟨97, 105, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_29 :
    lm207ba_odBoxOk 0 ⟨105, 113, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_30 :
    lm207ba_odBoxOk 0 ⟨113, 121, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_31 :
    lm207ba_odBoxOk 0 ⟨121, 129, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_32 :
    lm207ba_odBoxOk 0 ⟨129, 137, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_33 :
    lm207ba_odBoxOk 0 ⟨137, 145, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_34 :
    lm207ba_odBoxOk 0 ⟨145, 153, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_35 :
    lm207ba_odBoxOk 0 ⟨153, 161, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_36 :
    lm207ba_odBoxOk 0 ⟨161, 169, 8, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_37 :
    lm207ba_odBoxOk 0 ⟨169, 177, 8, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_38 :
    lm207ba_odBoxOk 0 ⟨177, 193, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_39 :
    lm207ba_odBoxOk 0 ⟨193, 209, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_40 :
    lm207ba_odBoxOk 0 ⟨209, 225, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_41 :
    lm207ba_odBoxOk 0 ⟨225, 241, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_42 :
    lm207ba_odBoxOk 0 ⟨241, 257, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_43 :
    lm207ba_odBoxOk 0 ⟨257, 273, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_44 :
    lm207ba_odBoxOk 0 ⟨273, 289, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_45 :
    lm207ba_odBoxOk 0 ⟨578, 609, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od0_46 :
    lm207ba_odBoxOk 0 ⟨609, 640, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm207ba_od0_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_pPos lm207ba_pNeg
      lm207ba_pPosCol lm207ba_pNegCol 4024 4036 9470 9495 8000 0
      40 1 3 1 lm207ba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od0_46 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
