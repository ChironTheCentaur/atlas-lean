/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bbbCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5045, 0.5060] x [0.8875, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm1LoB13bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB13bbb_ev2_0 :
    lm1LoB13bbb_evBoxOk 2 ⟨192, 193, 64, 9, 6, 2⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_1 :
    lm1LoB13bbb_evBoxOk 2 ⟨193, 195, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_2 :
    lm1LoB13bbb_evBoxOk 2 ⟨195, 199, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_3 :
    lm1LoB13bbb_evBoxOk 2 ⟨199, 207, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_4 :
    lm1LoB13bbb_evBoxOk 2 ⟨207, 215, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_5 :
    lm1LoB13bbb_evBoxOk 2 ⟨215, 223, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_6 :
    lm1LoB13bbb_evBoxOk 2 ⟨223, 231, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_7 :
    lm1LoB13bbb_evBoxOk 2 ⟨231, 239, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_8 :
    lm1LoB13bbb_evBoxOk 2 ⟨239, 255, 64, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_9 :
    lm1LoB13bbb_evBoxOk 2 ⟨255, 271, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_10 :
    lm1LoB13bbb_evBoxOk 2 ⟨271, 287, 64, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_11 :
    lm1LoB13bbb_evBoxOk 2 ⟨287, 295, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_12 :
    lm1LoB13bbb_evBoxOk 2 ⟨295, 303, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_13 :
    lm1LoB13bbb_evBoxOk 2 ⟨303, 311, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_14 :
    lm1LoB13bbb_evBoxOk 2 ⟨311, 319, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_15 :
    lm1LoB13bbb_evBoxOk 2 ⟨319, 327, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_16 :
    lm1LoB13bbb_evBoxOk 2 ⟨327, 335, 64, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_17 :
    lm1LoB13bbb_evBoxOk 2 ⟨335, 339, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_18 :
    lm1LoB13bbb_evBoxOk 2 ⟨339, 343, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_19 :
    lm1LoB13bbb_evBoxOk 2 ⟨343, 347, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_20 :
    lm1LoB13bbb_evBoxOk 2 ⟨347, 351, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_21 :
    lm1LoB13bbb_evBoxOk 2 ⟨351, 359, 64, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_22 :
    lm1LoB13bbb_evBoxOk 2 ⟨359, 367, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_23 :
    lm1LoB13bbb_evBoxOk 2 ⟨367, 375, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_24 :
    lm1LoB13bbb_evBoxOk 2 ⟨375, 383, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_25 :
    lm1LoB13bbb_evBoxOk 2 ⟨383, 399, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_26 :
    lm1LoB13bbb_evBoxOk 2 ⟨399, 415, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_27 :
    lm1LoB13bbb_evBoxOk 2 ⟨415, 431, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_28 :
    lm1LoB13bbb_evBoxOk 2 ⟨431, 447, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_29 :
    lm1LoB13bbb_evBoxOk 2 ⟨447, 479, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_30 :
    lm1LoB13bbb_evBoxOk 2 ⟨479, 511, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_31 :
    lm1LoB13bbb_evBoxOk 2 ⟨511, 543, 64, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_32 :
    lm1LoB13bbb_evBoxOk 2 ⟨543, 575, 64, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_33 :
    lm1LoB13bbb_evBoxOk 2 ⟨575, 607, 64, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_34 :
    lm1LoB13bbb_evBoxOk 2 ⟨607, 671, 64, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_35 :
    lm1LoB13bbb_evBoxOk 2 ⟨671, 735, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_36 :
    lm1LoB13bbb_evBoxOk 2 ⟨735, 799, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_37 :
    lm1LoB13bbb_evBoxOk 2 ⟨799, 863, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_38 :
    lm1LoB13bbb_evBoxOk 2 ⟨863, 927, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_39 :
    lm1LoB13bbb_evBoxOk 2 ⟨927, 991, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_40 :
    lm1LoB13bbb_evBoxOk 2 ⟨991, 1119, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_41 :
    lm1LoB13bbb_evBoxOk 2 ⟨2238, 2399, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev2_42 :
    lm1LoB13bbb_evBoxOk 2 ⟨2399, 2560, 128, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB13bbb_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      lm1LoB13bbb_hsI lm1LoB13bbb_hσI lm1LoB13bbb_heI
      2 20 1 3 1 lm1LoB13bbb_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev2_42 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
