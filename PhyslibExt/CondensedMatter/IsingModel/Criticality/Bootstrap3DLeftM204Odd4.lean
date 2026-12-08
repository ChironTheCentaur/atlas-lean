/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM204Core

/-!
# Mixed Odd Continuum Chunk 4 for `[0.5030, 0.5045] x [1.1400, 1.1525]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm204` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm204_od4_0 :
    lm204_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm204_od4_1 :
    lm204_odBoxOk 4 ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm204_od4_2 :
    lm204_odBoxOk 4 ⟨42, 43, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm204_od4_3 :
    lm204_odBoxOk 4 ⟨43, 44, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm204_od4_4 :
    lm204_odBoxOk 4 ⟨44, 45, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_5 :
    lm204_odBoxOk 4 ⟨90, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_6 :
    lm204_odBoxOk 4 ⟨91, 92, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_7 :
    lm204_odBoxOk 4 ⟨92, 93, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_8 :
    lm204_odBoxOk 4 ⟨93, 94, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_9 :
    lm204_odBoxOk 4 ⟨94, 95, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_10 :
    lm204_odBoxOk 4 ⟨95, 96, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_11 :
    lm204_odBoxOk 4 ⟨96, 97, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_12 :
    lm204_odBoxOk 4 ⟨97, 98, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_13 :
    lm204_odBoxOk 4 ⟨98, 99, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_14 :
    lm204_odBoxOk 4 ⟨99, 101, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_15 :
    lm204_odBoxOk 4 ⟨101, 103, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_16 :
    lm204_odBoxOk 4 ⟨103, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_17 :
    lm204_odBoxOk 4 ⟨105, 107, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_18 :
    lm204_odBoxOk 4 ⟨107, 111, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_19 :
    lm204_odBoxOk 4 ⟨111, 115, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_20 :
    lm204_odBoxOk 4 ⟨115, 119, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_21 :
    lm204_odBoxOk 4 ⟨119, 123, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_22 :
    lm204_odBoxOk 4 ⟨123, 127, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_23 :
    lm204_odBoxOk 4 ⟨127, 131, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_24 :
    lm204_odBoxOk 4 ⟨131, 139, 16, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_25 :
    lm204_odBoxOk 4 ⟨139, 147, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_26 :
    lm204_odBoxOk 4 ⟨147, 155, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_27 :
    lm204_odBoxOk 4 ⟨155, 163, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_28 :
    lm204_odBoxOk 4 ⟨163, 171, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_29 :
    lm204_odBoxOk 4 ⟨171, 179, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_30 :
    lm204_odBoxOk 4 ⟨179, 187, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_31 :
    lm204_odBoxOk 4 ⟨187, 195, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_32 :
    lm204_odBoxOk 4 ⟨195, 203, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_33 :
    lm204_odBoxOk 4 ⟨203, 219, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_34 :
    lm204_odBoxOk 4 ⟨219, 235, 16, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_35 :
    lm204_odBoxOk 4 ⟨235, 251, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_36 :
    lm204_odBoxOk 4 ⟨251, 267, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_37 :
    lm204_odBoxOk 4 ⟨267, 283, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_38 :
    lm204_odBoxOk 4 ⟨283, 299, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_39 :
    lm204_odBoxOk 4 ⟨299, 315, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_40 :
    lm204_odBoxOk 4 ⟨315, 331, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_41 :
    lm204_odBoxOk 4 ⟨331, 347, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_42 :
    lm204_odBoxOk 4 ⟨347, 363, 16, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_43 :
    lm204_odBoxOk 4 ⟨363, 395, 16, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_44 :
    lm204_odBoxOk 4 ⟨395, 427, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_45 :
    lm204_odBoxOk 4 ⟨427, 459, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_46 :
    lm204_odBoxOk 4 ⟨459, 491, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_47 :
    lm204_odBoxOk 4 ⟨491, 523, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_48 :
    lm204_odBoxOk 4 ⟨523, 555, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_49 :
    lm204_odBoxOk 4 ⟨555, 587, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm204_od4_50 :
    lm204_odBoxOk 4 ⟨587, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm204_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm204_pPos lm204_pNeg
      lm204_pPosCol lm204_pNegCol 1006 1009 2280 2305 2000 4
      40 1 5 1 lm204_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm204_od4_50 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
