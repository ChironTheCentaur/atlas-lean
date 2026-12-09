/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5090, 0.5120] x [1.0875, 1.11875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3HiB11a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11a_ev2_0 :
    lm3HiB11a_evBoxOk 2 ⟨48, 49, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_1 :
    lm3HiB11a_evBoxOk 2 ⟨49, 50, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_2 :
    lm3HiB11a_evBoxOk 2 ⟨50, 51, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_3 :
    lm3HiB11a_evBoxOk 2 ⟨51, 52, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_4 :
    lm3HiB11a_evBoxOk 2 ⟨26, 27, 8, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_5 :
    lm3HiB11a_evBoxOk 2 ⟨27, 28, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_6 :
    lm3HiB11a_evBoxOk 2 ⟨28, 29, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_7 :
    lm3HiB11a_evBoxOk 2 ⟨29, 30, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_8 :
    lm3HiB11a_evBoxOk 2 ⟨30, 31, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_9 :
    lm3HiB11a_evBoxOk 2 ⟨31, 32, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_10 :
    lm3HiB11a_evBoxOk 2 ⟨32, 33, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_11 :
    lm3HiB11a_evBoxOk 2 ⟨33, 34, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_12 :
    lm3HiB11a_evBoxOk 2 ⟨34, 35, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_13 :
    lm3HiB11a_evBoxOk 2 ⟨35, 36, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_14 :
    lm3HiB11a_evBoxOk 2 ⟨36, 37, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_15 :
    lm3HiB11a_evBoxOk 2 ⟨37, 38, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_16 :
    lm3HiB11a_evBoxOk 2 ⟨38, 39, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_17 :
    lm3HiB11a_evBoxOk 2 ⟨39, 40, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_18 :
    lm3HiB11a_evBoxOk 2 ⟨40, 41, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_19 :
    lm3HiB11a_evBoxOk 2 ⟨41, 42, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_20 :
    lm3HiB11a_evBoxOk 2 ⟨42, 43, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_21 :
    lm3HiB11a_evBoxOk 2 ⟨43, 44, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_22 :
    lm3HiB11a_evBoxOk 2 ⟨44, 45, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_23 :
    lm3HiB11a_evBoxOk 2 ⟨45, 46, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_24 :
    lm3HiB11a_evBoxOk 2 ⟨46, 47, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_25 :
    lm3HiB11a_evBoxOk 2 ⟨47, 48, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_26 :
    lm3HiB11a_evBoxOk 2 ⟨48, 49, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_27 :
    lm3HiB11a_evBoxOk 2 ⟨49, 50, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_28 :
    lm3HiB11a_evBoxOk 2 ⟨25, 26, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_29 :
    lm3HiB11a_evBoxOk 2 ⟨26, 27, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_30 :
    lm3HiB11a_evBoxOk 2 ⟨27, 28, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_31 :
    lm3HiB11a_evBoxOk 2 ⟨28, 29, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_32 :
    lm3HiB11a_evBoxOk 2 ⟨29, 30, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_33 :
    lm3HiB11a_evBoxOk 2 ⟨30, 31, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_34 :
    lm3HiB11a_evBoxOk 2 ⟨31, 32, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_35 :
    lm3HiB11a_evBoxOk 2 ⟨16, 17, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_36 :
    lm3HiB11a_evBoxOk 2 ⟨17, 18, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_37 :
    lm3HiB11a_evBoxOk 2 ⟨18, 19, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_38 :
    lm3HiB11a_evBoxOk 2 ⟨19, 20, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_39 :
    lm3HiB11a_evBoxOk 2 ⟨20, 21, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_40 :
    lm3HiB11a_evBoxOk 2 ⟨21, 22, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_41 :
    lm3HiB11a_evBoxOk 2 ⟨22, 23, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_42 :
    lm3HiB11a_evBoxOk 2 ⟨23, 25, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_43 :
    lm3HiB11a_evBoxOk 2 ⟨25, 27, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_44 :
    lm3HiB11a_evBoxOk 2 ⟨27, 29, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_45 :
    lm3HiB11a_evBoxOk 2 ⟨29, 31, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_46 :
    lm3HiB11a_evBoxOk 2 ⟨31, 33, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_47 :
    lm3HiB11a_evBoxOk 2 ⟨33, 35, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_48 :
    lm3HiB11a_evBoxOk 2 ⟨35, 37, 2, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_49 :
    lm3HiB11a_evBoxOk 2 ⟨37, 39, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_50 :
    lm3HiB11a_evBoxOk 2 ⟨39, 43, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_51 :
    lm3HiB11a_evBoxOk 2 ⟨43, 47, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_52 :
    lm3HiB11a_evBoxOk 2 ⟨47, 51, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_53 :
    lm3HiB11a_evBoxOk 2 ⟨51, 55, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_54 :
    lm3HiB11a_evBoxOk 2 ⟨55, 59, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev2_55 :
    lm3HiB11a_evBoxOk 2 ⟨59, 64, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB11a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      2 32 1 3 1 lm3HiB11a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev2_55 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
