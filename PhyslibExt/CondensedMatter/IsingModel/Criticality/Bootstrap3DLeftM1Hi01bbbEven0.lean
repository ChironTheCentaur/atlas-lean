/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01bbbCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5000, 0.5030] x [0.99375, 1.0000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm1Hi01bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi01bbb_ev0_0 :
    lm1Hi01bbb_evBoxOk 0 ⟨24, 25, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_1 :
    lm1Hi01bbb_evBoxOk 0 ⟨25, 26, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_2 :
    lm1Hi01bbb_evBoxOk 0 ⟨26, 27, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_3 :
    lm1Hi01bbb_evBoxOk 0 ⟨27, 28, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_4 :
    lm1Hi01bbb_evBoxOk 0 ⟨14, 15, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_5 :
    lm1Hi01bbb_evBoxOk 0 ⟨15, 16, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_6 :
    lm1Hi01bbb_evBoxOk 0 ⟨16, 17, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_7 :
    lm1Hi01bbb_evBoxOk 0 ⟨17, 18, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_8 :
    lm1Hi01bbb_evBoxOk 0 ⟨18, 19, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_9 :
    lm1Hi01bbb_evBoxOk 0 ⟨19, 20, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_10 :
    lm1Hi01bbb_evBoxOk 0 ⟨20, 21, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_11 :
    lm1Hi01bbb_evBoxOk 0 ⟨21, 22, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_12 :
    lm1Hi01bbb_evBoxOk 0 ⟨22, 23, 4, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_13 :
    lm1Hi01bbb_evBoxOk 0 ⟨23, 24, 4, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_14 :
    lm1Hi01bbb_evBoxOk 0 ⟨24, 25, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_15 :
    lm1Hi01bbb_evBoxOk 0 ⟨25, 26, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_16 :
    lm1Hi01bbb_evBoxOk 0 ⟨26, 27, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_17 :
    lm1Hi01bbb_evBoxOk 0 ⟨27, 29, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_18 :
    lm1Hi01bbb_evBoxOk 0 ⟨29, 31, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_19 :
    lm1Hi01bbb_evBoxOk 0 ⟨31, 33, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_20 :
    lm1Hi01bbb_evBoxOk 0 ⟨33, 35, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_21 :
    lm1Hi01bbb_evBoxOk 0 ⟨35, 37, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_22 :
    lm1Hi01bbb_evBoxOk 0 ⟨37, 39, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_23 :
    lm1Hi01bbb_evBoxOk 0 ⟨39, 41, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_24 :
    lm1Hi01bbb_evBoxOk 0 ⟨41, 43, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_25 :
    lm1Hi01bbb_evBoxOk 0 ⟨43, 45, 4, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_26 :
    lm1Hi01bbb_evBoxOk 0 ⟨45, 47, 4, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_27 :
    lm1Hi01bbb_evBoxOk 0 ⟨47, 49, 4, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_28 :
    lm1Hi01bbb_evBoxOk 0 ⟨49, 51, 4, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_29 :
    lm1Hi01bbb_evBoxOk 0 ⟨51, 55, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_30 :
    lm1Hi01bbb_evBoxOk 0 ⟨55, 59, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_31 :
    lm1Hi01bbb_evBoxOk 0 ⟨59, 63, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_32 :
    lm1Hi01bbb_evBoxOk 0 ⟨63, 67, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_33 :
    lm1Hi01bbb_evBoxOk 0 ⟨67, 71, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_34 :
    lm1Hi01bbb_evBoxOk 0 ⟨71, 75, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_35 :
    lm1Hi01bbb_evBoxOk 0 ⟨75, 79, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_36 :
    lm1Hi01bbb_evBoxOk 0 ⟨79, 83, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_37 :
    lm1Hi01bbb_evBoxOk 0 ⟨83, 87, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_38 :
    lm1Hi01bbb_evBoxOk 0 ⟨87, 91, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_39 :
    lm1Hi01bbb_evBoxOk 0 ⟨91, 99, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_40 :
    lm1Hi01bbb_evBoxOk 0 ⟨99, 107, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_41 :
    lm1Hi01bbb_evBoxOk 0 ⟨107, 115, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_42 :
    lm1Hi01bbb_evBoxOk 0 ⟨115, 123, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_43 :
    lm1Hi01bbb_evBoxOk 0 ⟨123, 131, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_44 :
    lm1Hi01bbb_evBoxOk 0 ⟨262, 275, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_ev0_45 :
    lm1Hi01bbb_evBoxOk 0 ⟨275, 288, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_m11 lm1Hi01bbb_m12 lm1Hi01bbb_m22
      lm1Hi01bbb_m11Col lm1Hi01bbb_m12Col lm1Hi01bbb_m22Col
      lm1Hi01bbb_hsI lm1Hi01bbb_hσI lm1Hi01bbb_heI
      0 36 1 3 1 lm1Hi01bbb_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_ev0_45 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
