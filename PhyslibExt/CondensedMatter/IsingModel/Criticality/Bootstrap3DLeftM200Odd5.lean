/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM200Core

/-!
# Mixed Odd Continuum Chunk 5 for `[0.5030, 0.5045] x [1.0900, 1.1025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `lm200` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm200_od5_0 :
    lm200_odBoxOk 5 ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm200_od5_1 :
    lm200_odBoxOk 5 ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm200_od5_2 :
    lm200_odBoxOk 5 ⟨50, 51, 8, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm200_od5_3 :
    lm200_odBoxOk 5 ⟨102, 103, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm200_od5_4 :
    lm200_odBoxOk 5 ⟨103, 104, 16, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm200_od5_5 :
    lm200_odBoxOk 5 ⟨104, 105, 16, 34, 13, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_6 :
    lm200_odBoxOk 5 ⟨105, 106, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_7 :
    lm200_odBoxOk 5 ⟨106, 107, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_8 :
    lm200_odBoxOk 5 ⟨107, 108, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_9 :
    lm200_odBoxOk 5 ⟨108, 109, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_10 :
    lm200_odBoxOk 5 ⟨109, 111, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_11 :
    lm200_odBoxOk 5 ⟨111, 113, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_12 :
    lm200_odBoxOk 5 ⟨113, 115, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_13 :
    lm200_odBoxOk 5 ⟨115, 117, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_14 :
    lm200_odBoxOk 5 ⟨117, 121, 16, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_15 :
    lm200_odBoxOk 5 ⟨121, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_16 :
    lm200_odBoxOk 5 ⟨125, 129, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_17 :
    lm200_odBoxOk 5 ⟨129, 133, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_18 :
    lm200_odBoxOk 5 ⟨133, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_19 :
    lm200_odBoxOk 5 ⟨137, 141, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_20 :
    lm200_odBoxOk 5 ⟨141, 145, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_21 :
    lm200_odBoxOk 5 ⟨145, 149, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_22 :
    lm200_odBoxOk 5 ⟨149, 157, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_23 :
    lm200_odBoxOk 5 ⟨157, 165, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_24 :
    lm200_odBoxOk 5 ⟨165, 173, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_25 :
    lm200_odBoxOk 5 ⟨173, 181, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_26 :
    lm200_odBoxOk 5 ⟨181, 189, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_27 :
    lm200_odBoxOk 5 ⟨189, 197, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_28 :
    lm200_odBoxOk 5 ⟨197, 205, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_29 :
    lm200_odBoxOk 5 ⟨205, 221, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_30 :
    lm200_odBoxOk 5 ⟨221, 237, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_31 :
    lm200_odBoxOk 5 ⟨237, 253, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_32 :
    lm200_odBoxOk 5 ⟨253, 269, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_33 :
    lm200_odBoxOk 5 ⟨269, 285, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_34 :
    lm200_odBoxOk 5 ⟨285, 301, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_35 :
    lm200_odBoxOk 5 ⟨301, 333, 16, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_36 :
    lm200_odBoxOk 5 ⟨333, 365, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_37 :
    lm200_odBoxOk 5 ⟨365, 397, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_38 :
    lm200_odBoxOk 5 ⟨397, 429, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_39 :
    lm200_odBoxOk 5 ⟨429, 461, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_40 :
    lm200_odBoxOk 5 ⟨461, 493, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_41 :
    lm200_odBoxOk 5 ⟨493, 525, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_42 :
    lm200_odBoxOk 5 ⟨525, 589, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od5_43 :
    lm200_odBoxOk 5 ⟨589, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm200_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_pPos lm200_pNeg
      lm200_pPosCol lm200_pNegCol 1006 1009 2180 2205 2000 5
      40 1 6 1 lm200_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od5_43 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
