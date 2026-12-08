/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB01Core

/-!
# Mixed Even Continuum Chunk 1 for `[0.5120, 0.5145] x [1.08750, 1.12500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm6HiB01` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB01_ev2_0 :
    lm6HiB01_evBoxOk 2 ⟨48, 49, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_1 :
    lm6HiB01_evBoxOk 2 ⟨49, 50, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_2 :
    lm6HiB01_evBoxOk 2 ⟨25, 26, 8, 19, 5, 2⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_3 :
    lm6HiB01_evBoxOk 2 ⟨26, 27, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_4 :
    lm6HiB01_evBoxOk 2 ⟨27, 28, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_5 :
    lm6HiB01_evBoxOk 2 ⟨28, 29, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_6 :
    lm6HiB01_evBoxOk 2 ⟨29, 30, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_7 :
    lm6HiB01_evBoxOk 2 ⟨30, 31, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_8 :
    lm6HiB01_evBoxOk 2 ⟨31, 32, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_9 :
    lm6HiB01_evBoxOk 2 ⟨32, 33, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_10 :
    lm6HiB01_evBoxOk 2 ⟨33, 34, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_11 :
    lm6HiB01_evBoxOk 2 ⟨34, 35, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_12 :
    lm6HiB01_evBoxOk 2 ⟨35, 36, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_13 :
    lm6HiB01_evBoxOk 2 ⟨36, 37, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_14 :
    lm6HiB01_evBoxOk 2 ⟨37, 38, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_15 :
    lm6HiB01_evBoxOk 2 ⟨38, 39, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_16 :
    lm6HiB01_evBoxOk 2 ⟨39, 40, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_17 :
    lm6HiB01_evBoxOk 2 ⟨40, 41, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_18 :
    lm6HiB01_evBoxOk 2 ⟨41, 42, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_19 :
    lm6HiB01_evBoxOk 2 ⟨42, 43, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_20 :
    lm6HiB01_evBoxOk 2 ⟨43, 44, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_21 :
    lm6HiB01_evBoxOk 2 ⟨44, 45, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_22 :
    lm6HiB01_evBoxOk 2 ⟨45, 46, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_23 :
    lm6HiB01_evBoxOk 2 ⟨46, 47, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_24 :
    lm6HiB01_evBoxOk 2 ⟨47, 48, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_25 :
    lm6HiB01_evBoxOk 2 ⟨48, 49, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_26 :
    lm6HiB01_evBoxOk 2 ⟨49, 51, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_27 :
    lm6HiB01_evBoxOk 2 ⟨51, 53, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_28 :
    lm6HiB01_evBoxOk 2 ⟨53, 55, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_29 :
    lm6HiB01_evBoxOk 2 ⟨55, 57, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_30 :
    lm6HiB01_evBoxOk 2 ⟨57, 59, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_31 :
    lm6HiB01_evBoxOk 2 ⟨59, 61, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_32 :
    lm6HiB01_evBoxOk 2 ⟨61, 63, 8, 17, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_33 :
    lm6HiB01_evBoxOk 2 ⟨63, 65, 8, 17, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_34 :
    lm6HiB01_evBoxOk 2 ⟨65, 69, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_35 :
    lm6HiB01_evBoxOk 2 ⟨69, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_36 :
    lm6HiB01_evBoxOk 2 ⟨73, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_37 :
    lm6HiB01_evBoxOk 2 ⟨77, 81, 8, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_38 :
    lm6HiB01_evBoxOk 2 ⟨81, 85, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_39 :
    lm6HiB01_evBoxOk 2 ⟨85, 89, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_40 :
    lm6HiB01_evBoxOk 2 ⟨89, 93, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_41 :
    lm6HiB01_evBoxOk 2 ⟨93, 97, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_42 :
    lm6HiB01_evBoxOk 2 ⟨97, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_43 :
    lm6HiB01_evBoxOk 2 ⟨105, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_44 :
    lm6HiB01_evBoxOk 2 ⟨113, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_45 :
    lm6HiB01_evBoxOk 2 ⟨121, 129, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_46 :
    lm6HiB01_evBoxOk 2 ⟨129, 137, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_47 :
    lm6HiB01_evBoxOk 2 ⟨137, 145, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_48 :
    lm6HiB01_evBoxOk 2 ⟨145, 153, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_49 :
    lm6HiB01_evBoxOk 2 ⟨153, 161, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_50 :
    lm6HiB01_evBoxOk 2 ⟨161, 177, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_51 :
    lm6HiB01_evBoxOk 2 ⟨177, 193, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_52 :
    lm6HiB01_evBoxOk 2 ⟨193, 209, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_53 :
    lm6HiB01_evBoxOk 2 ⟨209, 225, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_54 :
    lm6HiB01_evBoxOk 2 ⟨225, 241, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_55 :
    lm6HiB01_evBoxOk 2 ⟨241, 257, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_56 :
    lm6HiB01_evBoxOk 2 ⟨257, 273, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_57 :
    lm6HiB01_evBoxOk 2 ⟨273, 289, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev2_58 :
    lm6HiB01_evBoxOk 2 ⟨289, 320, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB01_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB01_m11 lm6HiB01_m12 lm6HiB01_m22
      lm6HiB01_m11Col lm6HiB01_m12Col lm6HiB01_m22Col
      lm6HiB01_hsI lm6HiB01_hσI lm6HiB01_heI
      2 40 1 3 1 lm6HiB01_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev2_58 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
