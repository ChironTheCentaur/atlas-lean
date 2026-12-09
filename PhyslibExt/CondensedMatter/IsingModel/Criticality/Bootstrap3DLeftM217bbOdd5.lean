/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217bbCore

/-!
# Mixed Odd Continuum Chunk 5 for `[0.5045, 0.5060] x [1.186875, 1.1900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `lm217bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217bb_od5_0 :
    lm217bb_odBoxOk 5 ⟨48, 49, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_1 :
    lm217bb_odBoxOk 5 ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_2 :
    lm217bb_odBoxOk 5 ⟨100, 101, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_3 :
    lm217bb_odBoxOk 5 ⟨101, 102, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_4 :
    lm217bb_odBoxOk 5 ⟨102, 103, 16, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_5 :
    lm217bb_odBoxOk 5 ⟨103, 104, 16, 34, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_6 :
    lm217bb_odBoxOk 5 ⟨208, 209, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_7 :
    lm217bb_odBoxOk 5 ⟨209, 210, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_8 :
    lm217bb_odBoxOk 5 ⟨210, 211, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_9 :
    lm217bb_odBoxOk 5 ⟨211, 212, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_10 :
    lm217bb_odBoxOk 5 ⟨106, 107, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_11 :
    lm217bb_odBoxOk 5 ⟨107, 108, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_12 :
    lm217bb_odBoxOk 5 ⟨108, 109, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_13 :
    lm217bb_odBoxOk 5 ⟨109, 111, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_14 :
    lm217bb_odBoxOk 5 ⟨111, 113, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_15 :
    lm217bb_odBoxOk 5 ⟨113, 115, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_16 :
    lm217bb_odBoxOk 5 ⟨115, 117, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_17 :
    lm217bb_odBoxOk 5 ⟨117, 119, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_18 :
    lm217bb_odBoxOk 5 ⟨119, 123, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_19 :
    lm217bb_odBoxOk 5 ⟨123, 127, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_20 :
    lm217bb_odBoxOk 5 ⟨127, 131, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_21 :
    lm217bb_odBoxOk 5 ⟨131, 135, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_22 :
    lm217bb_odBoxOk 5 ⟨135, 139, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_23 :
    lm217bb_odBoxOk 5 ⟨139, 143, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_24 :
    lm217bb_odBoxOk 5 ⟨143, 147, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_25 :
    lm217bb_odBoxOk 5 ⟨147, 151, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_26 :
    lm217bb_odBoxOk 5 ⟨151, 159, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_27 :
    lm217bb_odBoxOk 5 ⟨159, 167, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_28 :
    lm217bb_odBoxOk 5 ⟨167, 175, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_29 :
    lm217bb_odBoxOk 5 ⟨175, 183, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_30 :
    lm217bb_odBoxOk 5 ⟨183, 191, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_31 :
    lm217bb_odBoxOk 5 ⟨191, 199, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_32 :
    lm217bb_odBoxOk 5 ⟨199, 207, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_33 :
    lm217bb_odBoxOk 5 ⟨207, 223, 16, 28, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_34 :
    lm217bb_odBoxOk 5 ⟨223, 239, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_35 :
    lm217bb_odBoxOk 5 ⟨239, 255, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_36 :
    lm217bb_odBoxOk 5 ⟨255, 271, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_37 :
    lm217bb_odBoxOk 5 ⟨271, 287, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_38 :
    lm217bb_odBoxOk 5 ⟨287, 303, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_39 :
    lm217bb_odBoxOk 5 ⟨303, 335, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_40 :
    lm217bb_odBoxOk 5 ⟨335, 367, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_41 :
    lm217bb_odBoxOk 5 ⟨367, 399, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_42 :
    lm217bb_odBoxOk 5 ⟨399, 431, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_43 :
    lm217bb_odBoxOk 5 ⟨431, 463, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_44 :
    lm217bb_odBoxOk 5 ⟨463, 495, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_45 :
    lm217bb_odBoxOk 5 ⟨495, 527, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_46 :
    lm217bb_odBoxOk 5 ⟨527, 591, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od5_47 :
    lm217bb_odBoxOk 5 ⟨591, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm217bb_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_pPos lm217bb_pNeg
      lm217bb_pPosCol lm217bb_pNegCol 4036 4048 9495 9520 8000 5
      40 1 6 1 lm217bb_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od5_47 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
