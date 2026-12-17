/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM200Core

/-!
# Mixed Even Continuum Chunk 4 for `[0.5030, 0.5045] x [1.0900, 1.1025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `lm200` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm200_ev8_0 :
    lm200_evBoxOk 8 ⟨72, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_1 :
    lm200_evBoxOk 8 ⟨73, 74, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_2 :
    lm200_evBoxOk 8 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_3 :
    lm200_evBoxOk 8 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_4 :
    lm200_evBoxOk 8 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_5 :
    lm200_evBoxOk 8 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_6 :
    lm200_evBoxOk 8 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_7 :
    lm200_evBoxOk 8 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_8 :
    lm200_evBoxOk 8 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_9 :
    lm200_evBoxOk 8 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_10 :
    lm200_evBoxOk 8 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_11 :
    lm200_evBoxOk 8 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_12 :
    lm200_evBoxOk 8 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_13 :
    lm200_evBoxOk 8 ⟨85, 86, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_14 :
    lm200_evBoxOk 8 ⟨86, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_15 :
    lm200_evBoxOk 8 ⟨87, 88, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_16 :
    lm200_evBoxOk 8 ⟨88, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_17 :
    lm200_evBoxOk 8 ⟨89, 90, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_18 :
    lm200_evBoxOk 8 ⟨90, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_19 :
    lm200_evBoxOk 8 ⟨91, 92, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_20 :
    lm200_evBoxOk 8 ⟨92, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_21 :
    lm200_evBoxOk 8 ⟨93, 94, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_22 :
    lm200_evBoxOk 8 ⟨47, 48, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_23 :
    lm200_evBoxOk 8 ⟨48, 49, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_24 :
    lm200_evBoxOk 8 ⟨49, 50, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_25 :
    lm200_evBoxOk 8 ⟨50, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_26 :
    lm200_evBoxOk 8 ⟨51, 52, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_27 :
    lm200_evBoxOk 8 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_28 :
    lm200_evBoxOk 8 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_29 :
    lm200_evBoxOk 8 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_30 :
    lm200_evBoxOk 8 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_31 :
    lm200_evBoxOk 8 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_32 :
    lm200_evBoxOk 8 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_33 :
    lm200_evBoxOk 8 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_34 :
    lm200_evBoxOk 8 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_35 :
    lm200_evBoxOk 8 ⟨30, 31, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_36 :
    lm200_evBoxOk 8 ⟨31, 32, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_37 :
    lm200_evBoxOk 8 ⟨32, 33, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_38 :
    lm200_evBoxOk 8 ⟨33, 34, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_39 :
    lm200_evBoxOk 8 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_40 :
    lm200_evBoxOk 8 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_41 :
    lm200_evBoxOk 8 ⟨36, 37, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_42 :
    lm200_evBoxOk 8 ⟨37, 38, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_43 :
    lm200_evBoxOk 8 ⟨38, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_44 :
    lm200_evBoxOk 8 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_45 :
    lm200_evBoxOk 8 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_46 :
    lm200_evBoxOk 8 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_47 :
    lm200_evBoxOk 8 ⟨42, 43, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_48 :
    lm200_evBoxOk 8 ⟨43, 44, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_49 :
    lm200_evBoxOk 8 ⟨44, 45, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_50 :
    lm200_evBoxOk 8 ⟨45, 46, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_51 :
    lm200_evBoxOk 8 ⟨23, 24, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_52 :
    lm200_evBoxOk 8 ⟨24, 25, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_53 :
    lm200_evBoxOk 8 ⟨25, 26, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_54 :
    lm200_evBoxOk 8 ⟨26, 27, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_55 :
    lm200_evBoxOk 8 ⟨27, 28, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_56 :
    lm200_evBoxOk 8 ⟨28, 29, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev8_57 :
    lm200_evBoxOk 8 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev8_58 :
    lm200_evBoxOk 8 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev8_59 :
    lm200_evBoxOk 8 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev8_60 :
    lm200_evBoxOk 8 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev8_61 :
    lm200_evBoxOk 8 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev8_62 :
    lm200_evBoxOk 8 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev8_63 :
    lm200_evBoxOk 8 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev8_64 :
    lm200_evBoxOk 8 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev8_65 :
    lm200_evBoxOk 8 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev8_66 :
    lm200_evBoxOk 8 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev8_67 :
    lm200_evBoxOk 8 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm200_ev8_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      8 40 1 9 1 lm200_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev8_67 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
