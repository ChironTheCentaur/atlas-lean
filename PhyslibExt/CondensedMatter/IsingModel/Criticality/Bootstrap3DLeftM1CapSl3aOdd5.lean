/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3aCore

/-!
# Mixed Odd Continuum Chunk 5 for `[0.501828125, 0.501875] x [1.1355, 1.1450]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `lm1CapSl3a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3a_od5_0 :
    lm1CapSl3a_odBoxOk 5 ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_1 :
    lm1CapSl3a_odBoxOk 5 ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_2 :
    lm1CapSl3a_odBoxOk 5 ⟨50, 51, 8, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_3 :
    lm1CapSl3a_odBoxOk 5 ⟨102, 103, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_4 :
    lm1CapSl3a_odBoxOk 5 ⟨103, 104, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_5 :
    lm1CapSl3a_odBoxOk 5 ⟨104, 105, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_6 :
    lm1CapSl3a_odBoxOk 5 ⟨105, 106, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_7 :
    lm1CapSl3a_odBoxOk 5 ⟨106, 107, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_8 :
    lm1CapSl3a_odBoxOk 5 ⟨107, 108, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_9 :
    lm1CapSl3a_odBoxOk 5 ⟨108, 109, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_10 :
    lm1CapSl3a_odBoxOk 5 ⟨109, 111, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_11 :
    lm1CapSl3a_odBoxOk 5 ⟨111, 113, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_12 :
    lm1CapSl3a_odBoxOk 5 ⟨113, 115, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_13 :
    lm1CapSl3a_odBoxOk 5 ⟨115, 117, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_14 :
    lm1CapSl3a_odBoxOk 5 ⟨117, 121, 16, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_15 :
    lm1CapSl3a_odBoxOk 5 ⟨121, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_16 :
    lm1CapSl3a_odBoxOk 5 ⟨125, 129, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_17 :
    lm1CapSl3a_odBoxOk 5 ⟨129, 133, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_18 :
    lm1CapSl3a_odBoxOk 5 ⟨133, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_19 :
    lm1CapSl3a_odBoxOk 5 ⟨137, 141, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_20 :
    lm1CapSl3a_odBoxOk 5 ⟨141, 145, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_21 :
    lm1CapSl3a_odBoxOk 5 ⟨145, 153, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_22 :
    lm1CapSl3a_odBoxOk 5 ⟨153, 161, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_23 :
    lm1CapSl3a_odBoxOk 5 ⟨161, 169, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_24 :
    lm1CapSl3a_odBoxOk 5 ⟨169, 177, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_25 :
    lm1CapSl3a_odBoxOk 5 ⟨177, 185, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_26 :
    lm1CapSl3a_odBoxOk 5 ⟨185, 193, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_27 :
    lm1CapSl3a_odBoxOk 5 ⟨193, 201, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_28 :
    lm1CapSl3a_odBoxOk 5 ⟨201, 217, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_29 :
    lm1CapSl3a_odBoxOk 5 ⟨217, 233, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_30 :
    lm1CapSl3a_odBoxOk 5 ⟨233, 249, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_31 :
    lm1CapSl3a_odBoxOk 5 ⟨249, 265, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_32 :
    lm1CapSl3a_odBoxOk 5 ⟨265, 281, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_33 :
    lm1CapSl3a_odBoxOk 5 ⟨281, 297, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_34 :
    lm1CapSl3a_odBoxOk 5 ⟨297, 329, 16, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_35 :
    lm1CapSl3a_odBoxOk 5 ⟨329, 361, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_36 :
    lm1CapSl3a_odBoxOk 5 ⟨361, 393, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_37 :
    lm1CapSl3a_odBoxOk 5 ⟨393, 425, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_38 :
    lm1CapSl3a_odBoxOk 5 ⟨425, 457, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_39 :
    lm1CapSl3a_odBoxOk 5 ⟨457, 489, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_40 :
    lm1CapSl3a_odBoxOk 5 ⟨489, 521, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_41 :
    lm1CapSl3a_odBoxOk 5 ⟨521, 585, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od5_42 :
    lm1CapSl3a_odBoxOk 5 ⟨585, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl3a_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_pPos lm1CapSl3a_pNeg
      lm1CapSl3a_pPosCol lm1CapSl3a_pNegCol 32117 32120 72672 73280 64000 5
      40 1 6 1 lm1CapSl3a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od5_42 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
