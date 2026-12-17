/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM212Core

/-!
# Mixed Odd Continuum Chunk 4 for `[0.5045, 0.5060] x [1.1150, 1.1275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm212` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm212_od4_0 :
    lm212_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm212_od4_1 :
    lm212_odBoxOk 4 ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm212_od4_2 :
    lm212_odBoxOk 4 ⟨42, 43, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm212_od4_3 :
    lm212_odBoxOk 4 ⟨43, 44, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm212_od4_4 :
    lm212_odBoxOk 4 ⟨44, 45, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_5 :
    lm212_odBoxOk 4 ⟨45, 46, 8, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_6 :
    lm212_odBoxOk 4 ⟨92, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_7 :
    lm212_odBoxOk 4 ⟨93, 94, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_8 :
    lm212_odBoxOk 4 ⟨94, 95, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_9 :
    lm212_odBoxOk 4 ⟨95, 96, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_10 :
    lm212_odBoxOk 4 ⟨96, 97, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_11 :
    lm212_odBoxOk 4 ⟨97, 99, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_12 :
    lm212_odBoxOk 4 ⟨99, 101, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_13 :
    lm212_odBoxOk 4 ⟨101, 103, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_14 :
    lm212_odBoxOk 4 ⟨103, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_15 :
    lm212_odBoxOk 4 ⟨105, 107, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_16 :
    lm212_odBoxOk 4 ⟨107, 111, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_17 :
    lm212_odBoxOk 4 ⟨111, 115, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_18 :
    lm212_odBoxOk 4 ⟨115, 119, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_19 :
    lm212_odBoxOk 4 ⟨119, 123, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_20 :
    lm212_odBoxOk 4 ⟨123, 127, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_21 :
    lm212_odBoxOk 4 ⟨127, 131, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_22 :
    lm212_odBoxOk 4 ⟨131, 139, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_23 :
    lm212_odBoxOk 4 ⟨139, 147, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_24 :
    lm212_odBoxOk 4 ⟨147, 155, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_25 :
    lm212_odBoxOk 4 ⟨155, 163, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_26 :
    lm212_odBoxOk 4 ⟨163, 171, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_27 :
    lm212_odBoxOk 4 ⟨171, 179, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_28 :
    lm212_odBoxOk 4 ⟨179, 187, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_29 :
    lm212_odBoxOk 4 ⟨187, 195, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_30 :
    lm212_odBoxOk 4 ⟨195, 203, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_31 :
    lm212_odBoxOk 4 ⟨203, 219, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_32 :
    lm212_odBoxOk 4 ⟨219, 235, 16, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_33 :
    lm212_odBoxOk 4 ⟨235, 251, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_34 :
    lm212_odBoxOk 4 ⟨251, 267, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_35 :
    lm212_odBoxOk 4 ⟨267, 283, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_36 :
    lm212_odBoxOk 4 ⟨283, 299, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_37 :
    lm212_odBoxOk 4 ⟨299, 315, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_38 :
    lm212_odBoxOk 4 ⟨315, 331, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_39 :
    lm212_odBoxOk 4 ⟨331, 347, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_40 :
    lm212_odBoxOk 4 ⟨347, 363, 16, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_41 :
    lm212_odBoxOk 4 ⟨363, 395, 16, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_42 :
    lm212_odBoxOk 4 ⟨395, 427, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_43 :
    lm212_odBoxOk 4 ⟨427, 459, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_44 :
    lm212_odBoxOk 4 ⟨459, 491, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_45 :
    lm212_odBoxOk 4 ⟨491, 523, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_46 :
    lm212_odBoxOk 4 ⟨523, 555, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_47 :
    lm212_odBoxOk 4 ⟨555, 587, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od4_48 :
    lm212_odBoxOk 4 ⟨587, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm212_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm212_pPos lm212_pNeg
      lm212_pPosCol lm212_pNegCol 1009 1012 2230 2255 2000 4
      40 1 5 1 lm212_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od4_48 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
