/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13bCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5045, 0.5060] x [1.0450, 1.0900]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm1Hi13b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13b_ev0_0 :
    lm1Hi13b_evBoxOk 0 ⟨48, 49, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_1 :
    lm1Hi13b_evBoxOk 0 ⟨49, 50, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_2 :
    lm1Hi13b_evBoxOk 0 ⟨25, 26, 8, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_3 :
    lm1Hi13b_evBoxOk 0 ⟨26, 27, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_4 :
    lm1Hi13b_evBoxOk 0 ⟨27, 28, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_5 :
    lm1Hi13b_evBoxOk 0 ⟨28, 29, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_6 :
    lm1Hi13b_evBoxOk 0 ⟨29, 30, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_7 :
    lm1Hi13b_evBoxOk 0 ⟨30, 31, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_8 :
    lm1Hi13b_evBoxOk 0 ⟨31, 32, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_9 :
    lm1Hi13b_evBoxOk 0 ⟨32, 33, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_10 :
    lm1Hi13b_evBoxOk 0 ⟨33, 34, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_11 :
    lm1Hi13b_evBoxOk 0 ⟨34, 35, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_12 :
    lm1Hi13b_evBoxOk 0 ⟨35, 36, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_13 :
    lm1Hi13b_evBoxOk 0 ⟨36, 37, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_14 :
    lm1Hi13b_evBoxOk 0 ⟨37, 39, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_15 :
    lm1Hi13b_evBoxOk 0 ⟨39, 41, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_16 :
    lm1Hi13b_evBoxOk 0 ⟨41, 43, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_17 :
    lm1Hi13b_evBoxOk 0 ⟨43, 45, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_18 :
    lm1Hi13b_evBoxOk 0 ⟨45, 47, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_19 :
    lm1Hi13b_evBoxOk 0 ⟨47, 49, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_20 :
    lm1Hi13b_evBoxOk 0 ⟨49, 51, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_21 :
    lm1Hi13b_evBoxOk 0 ⟨51, 53, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_22 :
    lm1Hi13b_evBoxOk 0 ⟨53, 55, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_23 :
    lm1Hi13b_evBoxOk 0 ⟨55, 59, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_24 :
    lm1Hi13b_evBoxOk 0 ⟨59, 63, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_25 :
    lm1Hi13b_evBoxOk 0 ⟨63, 67, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_26 :
    lm1Hi13b_evBoxOk 0 ⟨67, 71, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_27 :
    lm1Hi13b_evBoxOk 0 ⟨71, 75, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_28 :
    lm1Hi13b_evBoxOk 0 ⟨75, 79, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_29 :
    lm1Hi13b_evBoxOk 0 ⟨79, 83, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_30 :
    lm1Hi13b_evBoxOk 0 ⟨83, 87, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_31 :
    lm1Hi13b_evBoxOk 0 ⟨87, 95, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_32 :
    lm1Hi13b_evBoxOk 0 ⟨95, 103, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_33 :
    lm1Hi13b_evBoxOk 0 ⟨103, 111, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_34 :
    lm1Hi13b_evBoxOk 0 ⟨111, 119, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_35 :
    lm1Hi13b_evBoxOk 0 ⟨119, 127, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_36 :
    lm1Hi13b_evBoxOk 0 ⟨127, 135, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_37 :
    lm1Hi13b_evBoxOk 0 ⟨135, 143, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_38 :
    lm1Hi13b_evBoxOk 0 ⟨143, 151, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_39 :
    lm1Hi13b_evBoxOk 0 ⟨151, 167, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_40 :
    lm1Hi13b_evBoxOk 0 ⟨167, 183, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_41 :
    lm1Hi13b_evBoxOk 0 ⟨183, 199, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_42 :
    lm1Hi13b_evBoxOk 0 ⟨199, 215, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_43 :
    lm1Hi13b_evBoxOk 0 ⟨215, 231, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_44 :
    lm1Hi13b_evBoxOk 0 ⟨231, 247, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_45 :
    lm1Hi13b_evBoxOk 0 ⟨247, 263, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev0_46 :
    lm1Hi13b_evBoxOk 0 ⟨263, 288, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi13b_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      lm1Hi13b_m11Col lm1Hi13b_m12Col lm1Hi13b_m22Col
      lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      0 36 1 3 1 lm1Hi13b_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev0_46 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
