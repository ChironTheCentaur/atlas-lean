/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5145, 0.5170] x [1.0000, 1.0250]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm6HiA12a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12a_ev2_0 :
    lm6HiA12a_evBoxOk 2 ⟨48, 49, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_1 :
    lm6HiA12a_evBoxOk 2 ⟨49, 50, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_2 :
    lm6HiA12a_evBoxOk 2 ⟨25, 26, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_3 :
    lm6HiA12a_evBoxOk 2 ⟨26, 27, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_4 :
    lm6HiA12a_evBoxOk 2 ⟨27, 28, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_5 :
    lm6HiA12a_evBoxOk 2 ⟨28, 29, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_6 :
    lm6HiA12a_evBoxOk 2 ⟨29, 30, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_7 :
    lm6HiA12a_evBoxOk 2 ⟨30, 31, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_8 :
    lm6HiA12a_evBoxOk 2 ⟨31, 32, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_9 :
    lm6HiA12a_evBoxOk 2 ⟨32, 33, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_10 :
    lm6HiA12a_evBoxOk 2 ⟨33, 34, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_11 :
    lm6HiA12a_evBoxOk 2 ⟨34, 35, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_12 :
    lm6HiA12a_evBoxOk 2 ⟨35, 36, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_13 :
    lm6HiA12a_evBoxOk 2 ⟨36, 37, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_14 :
    lm6HiA12a_evBoxOk 2 ⟨37, 38, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_15 :
    lm6HiA12a_evBoxOk 2 ⟨38, 39, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_16 :
    lm6HiA12a_evBoxOk 2 ⟨39, 40, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_17 :
    lm6HiA12a_evBoxOk 2 ⟨40, 41, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_18 :
    lm6HiA12a_evBoxOk 2 ⟨41, 42, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_19 :
    lm6HiA12a_evBoxOk 2 ⟨42, 43, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_20 :
    lm6HiA12a_evBoxOk 2 ⟨43, 44, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_21 :
    lm6HiA12a_evBoxOk 2 ⟨44, 45, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_22 :
    lm6HiA12a_evBoxOk 2 ⟨45, 46, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_23 :
    lm6HiA12a_evBoxOk 2 ⟨46, 47, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_24 :
    lm6HiA12a_evBoxOk 2 ⟨47, 48, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_25 :
    lm6HiA12a_evBoxOk 2 ⟨48, 49, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_26 :
    lm6HiA12a_evBoxOk 2 ⟨49, 50, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_27 :
    lm6HiA12a_evBoxOk 2 ⟨25, 26, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_28 :
    lm6HiA12a_evBoxOk 2 ⟨26, 27, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_29 :
    lm6HiA12a_evBoxOk 2 ⟨27, 28, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_30 :
    lm6HiA12a_evBoxOk 2 ⟨28, 29, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_31 :
    lm6HiA12a_evBoxOk 2 ⟨29, 30, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_32 :
    lm6HiA12a_evBoxOk 2 ⟨15, 16, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_33 :
    lm6HiA12a_evBoxOk 2 ⟨16, 17, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_34 :
    lm6HiA12a_evBoxOk 2 ⟨17, 18, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_35 :
    lm6HiA12a_evBoxOk 2 ⟨18, 19, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_36 :
    lm6HiA12a_evBoxOk 2 ⟨19, 20, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_37 :
    lm6HiA12a_evBoxOk 2 ⟨20, 21, 2, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_38 :
    lm6HiA12a_evBoxOk 2 ⟨21, 23, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_39 :
    lm6HiA12a_evBoxOk 2 ⟨23, 25, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_40 :
    lm6HiA12a_evBoxOk 2 ⟨25, 27, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_41 :
    lm6HiA12a_evBoxOk 2 ⟨27, 29, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_42 :
    lm6HiA12a_evBoxOk 2 ⟨29, 31, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_43 :
    lm6HiA12a_evBoxOk 2 ⟨31, 33, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_44 :
    lm6HiA12a_evBoxOk 2 ⟨33, 37, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_45 :
    lm6HiA12a_evBoxOk 2 ⟨37, 41, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_46 :
    lm6HiA12a_evBoxOk 2 ⟨41, 45, 2, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_47 :
    lm6HiA12a_evBoxOk 2 ⟨45, 49, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_48 :
    lm6HiA12a_evBoxOk 2 ⟨49, 53, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_49 :
    lm6HiA12a_evBoxOk 2 ⟨53, 57, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_50 :
    lm6HiA12a_evBoxOk 2 ⟨57, 61, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_51 :
    lm6HiA12a_evBoxOk 2 ⟨61, 69, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev2_52 :
    lm6HiA12a_evBoxOk 2 ⟨69, 72, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiA12a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_m11 lm6HiA12a_m12 lm6HiA12a_m22
      lm6HiA12a_m11Col lm6HiA12a_m12Col lm6HiA12a_m22Col
      lm6HiA12a_hsI lm6HiA12a_hσI lm6HiA12a_heI
      2 36 1 3 1 lm6HiA12a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev2_52 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
