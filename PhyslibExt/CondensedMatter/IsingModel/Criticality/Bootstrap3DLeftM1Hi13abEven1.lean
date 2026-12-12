/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13ab_ev2_0 :
    lm1Hi13ab_evBoxOk 2 ⟨48, 49, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_1 :
    lm1Hi13ab_evBoxOk 2 ⟨49, 50, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_2 :
    lm1Hi13ab_evBoxOk 2 ⟨25, 26, 8, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_3 :
    lm1Hi13ab_evBoxOk 2 ⟨26, 27, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_4 :
    lm1Hi13ab_evBoxOk 2 ⟨27, 28, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_5 :
    lm1Hi13ab_evBoxOk 2 ⟨28, 29, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_6 :
    lm1Hi13ab_evBoxOk 2 ⟨29, 30, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_7 :
    lm1Hi13ab_evBoxOk 2 ⟨30, 31, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_8 :
    lm1Hi13ab_evBoxOk 2 ⟨31, 32, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_9 :
    lm1Hi13ab_evBoxOk 2 ⟨32, 33, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_10 :
    lm1Hi13ab_evBoxOk 2 ⟨33, 34, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_11 :
    lm1Hi13ab_evBoxOk 2 ⟨34, 35, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_12 :
    lm1Hi13ab_evBoxOk 2 ⟨35, 36, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_13 :
    lm1Hi13ab_evBoxOk 2 ⟨36, 37, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_14 :
    lm1Hi13ab_evBoxOk 2 ⟨37, 38, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_15 :
    lm1Hi13ab_evBoxOk 2 ⟨38, 39, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_16 :
    lm1Hi13ab_evBoxOk 2 ⟨39, 40, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_17 :
    lm1Hi13ab_evBoxOk 2 ⟨40, 41, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_18 :
    lm1Hi13ab_evBoxOk 2 ⟨41, 42, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_19 :
    lm1Hi13ab_evBoxOk 2 ⟨42, 43, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_20 :
    lm1Hi13ab_evBoxOk 2 ⟨43, 44, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_21 :
    lm1Hi13ab_evBoxOk 2 ⟨44, 45, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_22 :
    lm1Hi13ab_evBoxOk 2 ⟨45, 46, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_23 :
    lm1Hi13ab_evBoxOk 2 ⟨46, 47, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_24 :
    lm1Hi13ab_evBoxOk 2 ⟨47, 48, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_25 :
    lm1Hi13ab_evBoxOk 2 ⟨48, 49, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_26 :
    lm1Hi13ab_evBoxOk 2 ⟨49, 51, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_27 :
    lm1Hi13ab_evBoxOk 2 ⟨51, 53, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_28 :
    lm1Hi13ab_evBoxOk 2 ⟨53, 55, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_29 :
    lm1Hi13ab_evBoxOk 2 ⟨55, 57, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_30 :
    lm1Hi13ab_evBoxOk 2 ⟨57, 59, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_31 :
    lm1Hi13ab_evBoxOk 2 ⟨59, 61, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_32 :
    lm1Hi13ab_evBoxOk 2 ⟨61, 63, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_33 :
    lm1Hi13ab_evBoxOk 2 ⟨63, 67, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_34 :
    lm1Hi13ab_evBoxOk 2 ⟨67, 71, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_35 :
    lm1Hi13ab_evBoxOk 2 ⟨71, 75, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_36 :
    lm1Hi13ab_evBoxOk 2 ⟨75, 79, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_37 :
    lm1Hi13ab_evBoxOk 2 ⟨79, 83, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_38 :
    lm1Hi13ab_evBoxOk 2 ⟨83, 87, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_39 :
    lm1Hi13ab_evBoxOk 2 ⟨87, 91, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_40 :
    lm1Hi13ab_evBoxOk 2 ⟨91, 99, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_41 :
    lm1Hi13ab_evBoxOk 2 ⟨99, 107, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_42 :
    lm1Hi13ab_evBoxOk 2 ⟨107, 115, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_43 :
    lm1Hi13ab_evBoxOk 2 ⟨115, 123, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_44 :
    lm1Hi13ab_evBoxOk 2 ⟨123, 131, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_45 :
    lm1Hi13ab_evBoxOk 2 ⟨131, 139, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_46 :
    lm1Hi13ab_evBoxOk 2 ⟨139, 147, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_47 :
    lm1Hi13ab_evBoxOk 2 ⟨147, 155, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_48 :
    lm1Hi13ab_evBoxOk 2 ⟨155, 171, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_49 :
    lm1Hi13ab_evBoxOk 2 ⟨171, 187, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_50 :
    lm1Hi13ab_evBoxOk 2 ⟨187, 203, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_51 :
    lm1Hi13ab_evBoxOk 2 ⟨203, 219, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_52 :
    lm1Hi13ab_evBoxOk 2 ⟨219, 235, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_53 :
    lm1Hi13ab_evBoxOk 2 ⟨235, 251, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_54 :
    lm1Hi13ab_evBoxOk 2 ⟨251, 267, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev2_55 :
    lm1Hi13ab_evBoxOk 2 ⟨267, 288, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      lm1Hi13ab_m11Col lm1Hi13ab_m12Col lm1Hi13ab_m22Col
      lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      2 36 1 3 1 lm1Hi13ab_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev2_55 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
