/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM205Core

/-!
# Mixed Odd Continuum Chunk 5 for `[0.5030, 0.5045] x [1.1525, 1.1650]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `lm205` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm205_od5_0 :
    lm205_odBoxOk 5 ⟨48, 49, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm205_od5_1 :
    lm205_odBoxOk 5 ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm205_od5_2 :
    lm205_odBoxOk 5 ⟨50, 51, 8, 34, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm205_od5_3 :
    lm205_odBoxOk 5 ⟨102, 103, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm205_od5_4 :
    lm205_odBoxOk 5 ⟨103, 104, 16, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm205_od5_5 :
    lm205_odBoxOk 5 ⟨104, 105, 16, 34, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_6 :
    lm205_odBoxOk 5 ⟨105, 106, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_7 :
    lm205_odBoxOk 5 ⟨106, 107, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_8 :
    lm205_odBoxOk 5 ⟨107, 108, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_9 :
    lm205_odBoxOk 5 ⟨108, 109, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_10 :
    lm205_odBoxOk 5 ⟨109, 111, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_11 :
    lm205_odBoxOk 5 ⟨111, 113, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_12 :
    lm205_odBoxOk 5 ⟨113, 115, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_13 :
    lm205_odBoxOk 5 ⟨115, 117, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_14 :
    lm205_odBoxOk 5 ⟨117, 121, 16, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_15 :
    lm205_odBoxOk 5 ⟨121, 125, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_16 :
    lm205_odBoxOk 5 ⟨125, 129, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_17 :
    lm205_odBoxOk 5 ⟨129, 133, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_18 :
    lm205_odBoxOk 5 ⟨133, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_19 :
    lm205_odBoxOk 5 ⟨137, 141, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_20 :
    lm205_odBoxOk 5 ⟨141, 145, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_21 :
    lm205_odBoxOk 5 ⟨145, 149, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_22 :
    lm205_odBoxOk 5 ⟨149, 153, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_23 :
    lm205_odBoxOk 5 ⟨153, 161, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_24 :
    lm205_odBoxOk 5 ⟨161, 169, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_25 :
    lm205_odBoxOk 5 ⟨169, 177, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_26 :
    lm205_odBoxOk 5 ⟨177, 185, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_27 :
    lm205_odBoxOk 5 ⟨185, 193, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_28 :
    lm205_odBoxOk 5 ⟨193, 201, 16, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_29 :
    lm205_odBoxOk 5 ⟨201, 209, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_30 :
    lm205_odBoxOk 5 ⟨209, 225, 16, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_31 :
    lm205_odBoxOk 5 ⟨225, 241, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_32 :
    lm205_odBoxOk 5 ⟨241, 257, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_33 :
    lm205_odBoxOk 5 ⟨257, 273, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_34 :
    lm205_odBoxOk 5 ⟨273, 289, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_35 :
    lm205_odBoxOk 5 ⟨289, 305, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_36 :
    lm205_odBoxOk 5 ⟨305, 337, 16, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_37 :
    lm205_odBoxOk 5 ⟨337, 369, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_38 :
    lm205_odBoxOk 5 ⟨369, 401, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_39 :
    lm205_odBoxOk 5 ⟨401, 433, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_40 :
    lm205_odBoxOk 5 ⟨433, 465, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_41 :
    lm205_odBoxOk 5 ⟨465, 497, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_42 :
    lm205_odBoxOk 5 ⟨497, 529, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_43 :
    lm205_odBoxOk 5 ⟨529, 593, 16, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm205_od5_44 :
    lm205_odBoxOk 5 ⟨593, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm205_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm205_pPos lm205_pNeg
      lm205_pPosCol lm205_pNegCol 1006 1009 2305 2330 2000 5
      40 1 6 1 lm205_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm205_od5_44 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
