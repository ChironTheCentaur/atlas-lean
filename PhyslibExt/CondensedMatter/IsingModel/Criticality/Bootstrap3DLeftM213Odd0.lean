/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM213Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5045, 0.5060] x [1.1275, 1.1400]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `lm213` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm213_od0_0 :
    lm213_odBoxOk 0 ⟨24, 25, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_1 :
    lm213_odBoxOk 0 ⟨25, 27, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_2 :
    lm213_odBoxOk 0 ⟨27, 29, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_3 :
    lm213_odBoxOk 0 ⟨29, 31, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_4 :
    lm213_odBoxOk 0 ⟨31, 33, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_5 :
    lm213_odBoxOk 0 ⟨33, 35, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_6 :
    lm213_odBoxOk 0 ⟨35, 37, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_7 :
    lm213_odBoxOk 0 ⟨37, 39, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_8 :
    lm213_odBoxOk 0 ⟨39, 41, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_9 :
    lm213_odBoxOk 0 ⟨41, 43, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_10 :
    lm213_odBoxOk 0 ⟨43, 45, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_11 :
    lm213_odBoxOk 0 ⟨45, 47, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_12 :
    lm213_odBoxOk 0 ⟨47, 49, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_13 :
    lm213_odBoxOk 0 ⟨49, 51, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_14 :
    lm213_odBoxOk 0 ⟨51, 53, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_15 :
    lm213_odBoxOk 0 ⟨53, 55, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_16 :
    lm213_odBoxOk 0 ⟨55, 57, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_17 :
    lm213_odBoxOk 0 ⟨57, 59, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_18 :
    lm213_odBoxOk 0 ⟨59, 63, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_19 :
    lm213_odBoxOk 0 ⟨63, 67, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_20 :
    lm213_odBoxOk 0 ⟨67, 71, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_21 :
    lm213_odBoxOk 0 ⟨71, 75, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_22 :
    lm213_odBoxOk 0 ⟨75, 79, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_23 :
    lm213_odBoxOk 0 ⟨79, 83, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_24 :
    lm213_odBoxOk 0 ⟨83, 87, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_25 :
    lm213_odBoxOk 0 ⟨87, 91, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_26 :
    lm213_odBoxOk 0 ⟨91, 95, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_27 :
    lm213_odBoxOk 0 ⟨95, 103, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_28 :
    lm213_odBoxOk 0 ⟨103, 111, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_29 :
    lm213_odBoxOk 0 ⟨111, 119, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_30 :
    lm213_odBoxOk 0 ⟨119, 127, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_31 :
    lm213_odBoxOk 0 ⟨127, 135, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_32 :
    lm213_odBoxOk 0 ⟨135, 143, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_33 :
    lm213_odBoxOk 0 ⟨143, 151, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_34 :
    lm213_odBoxOk 0 ⟨151, 159, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_35 :
    lm213_odBoxOk 0 ⟨159, 167, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_36 :
    lm213_odBoxOk 0 ⟨167, 175, 8, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_37 :
    lm213_odBoxOk 0 ⟨175, 191, 8, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_38 :
    lm213_odBoxOk 0 ⟨191, 207, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_39 :
    lm213_odBoxOk 0 ⟨207, 223, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_40 :
    lm213_odBoxOk 0 ⟨223, 239, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_41 :
    lm213_odBoxOk 0 ⟨239, 255, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_42 :
    lm213_odBoxOk 0 ⟨255, 271, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_43 :
    lm213_odBoxOk 0 ⟨271, 287, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_44 :
    lm213_odBoxOk 0 ⟨287, 303, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm213_od0_45 :
    lm213_odBoxOk 0 ⟨303, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm213_od0_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm213_pPos lm213_pNeg
      lm213_pPosCol lm213_pNegCol 1009 1012 2255 2280 2000 0
      40 1 3 1 lm213_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm213_od0_45 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
