/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11bbCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5090, 0.5120] x [1.0094, 1.0250]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3HiA11bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA11bb_ev2_0 :
    lm3HiA11bb_evBoxOk 2 ⟨192, 193, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_1 :
    lm3HiA11bb_evBoxOk 2 ⟨193, 195, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_2 :
    lm3HiA11bb_evBoxOk 2 ⟨195, 199, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_3 :
    lm3HiA11bb_evBoxOk 2 ⟨199, 207, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_4 :
    lm3HiA11bb_evBoxOk 2 ⟨207, 215, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_5 :
    lm3HiA11bb_evBoxOk 2 ⟨215, 223, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_6 :
    lm3HiA11bb_evBoxOk 2 ⟨223, 231, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_7 :
    lm3HiA11bb_evBoxOk 2 ⟨231, 239, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_8 :
    lm3HiA11bb_evBoxOk 2 ⟨239, 247, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_9 :
    lm3HiA11bb_evBoxOk 2 ⟨247, 255, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_10 :
    lm3HiA11bb_evBoxOk 2 ⟨255, 263, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_11 :
    lm3HiA11bb_evBoxOk 2 ⟨263, 279, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_12 :
    lm3HiA11bb_evBoxOk 2 ⟨279, 287, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_13 :
    lm3HiA11bb_evBoxOk 2 ⟨287, 295, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_14 :
    lm3HiA11bb_evBoxOk 2 ⟨295, 303, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_15 :
    lm3HiA11bb_evBoxOk 2 ⟨303, 311, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_16 :
    lm3HiA11bb_evBoxOk 2 ⟨311, 319, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_17 :
    lm3HiA11bb_evBoxOk 2 ⟨319, 327, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_18 :
    lm3HiA11bb_evBoxOk 2 ⟨327, 335, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_19 :
    lm3HiA11bb_evBoxOk 2 ⟨335, 343, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_20 :
    lm3HiA11bb_evBoxOk 2 ⟨343, 347, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_21 :
    lm3HiA11bb_evBoxOk 2 ⟨347, 351, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_22 :
    lm3HiA11bb_evBoxOk 2 ⟨351, 355, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_23 :
    lm3HiA11bb_evBoxOk 2 ⟨355, 359, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_24 :
    lm3HiA11bb_evBoxOk 2 ⟨359, 363, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_25 :
    lm3HiA11bb_evBoxOk 2 ⟨363, 367, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_26 :
    lm3HiA11bb_evBoxOk 2 ⟨367, 375, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_27 :
    lm3HiA11bb_evBoxOk 2 ⟨375, 383, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_28 :
    lm3HiA11bb_evBoxOk 2 ⟨383, 391, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_29 :
    lm3HiA11bb_evBoxOk 2 ⟨391, 399, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_30 :
    lm3HiA11bb_evBoxOk 2 ⟨399, 415, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_31 :
    lm3HiA11bb_evBoxOk 2 ⟨415, 431, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_32 :
    lm3HiA11bb_evBoxOk 2 ⟨431, 447, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_33 :
    lm3HiA11bb_evBoxOk 2 ⟨447, 463, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_34 :
    lm3HiA11bb_evBoxOk 2 ⟨463, 495, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_35 :
    lm3HiA11bb_evBoxOk 2 ⟨495, 527, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_36 :
    lm3HiA11bb_evBoxOk 2 ⟨527, 559, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_37 :
    lm3HiA11bb_evBoxOk 2 ⟨559, 591, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_38 :
    lm3HiA11bb_evBoxOk 2 ⟨591, 623, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_39 :
    lm3HiA11bb_evBoxOk 2 ⟨623, 655, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_40 :
    lm3HiA11bb_evBoxOk 2 ⟨655, 719, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_41 :
    lm3HiA11bb_evBoxOk 2 ⟨719, 783, 64, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_42 :
    lm3HiA11bb_evBoxOk 2 ⟨783, 847, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_43 :
    lm3HiA11bb_evBoxOk 2 ⟨847, 911, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_44 :
    lm3HiA11bb_evBoxOk 2 ⟨911, 975, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_45 :
    lm3HiA11bb_evBoxOk 2 ⟨975, 1039, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_46 :
    lm3HiA11bb_evBoxOk 2 ⟨1039, 1167, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_47 :
    lm3HiA11bb_evBoxOk 2 ⟨1167, 1295, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_48 :
    lm3HiA11bb_evBoxOk 2 ⟨1295, 1423, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_49 :
    lm3HiA11bb_evBoxOk 2 ⟨1423, 1551, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_50 :
    lm3HiA11bb_evBoxOk 2 ⟨1551, 1679, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_51 :
    lm3HiA11bb_evBoxOk 2 ⟨1679, 1807, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_52 :
    lm3HiA11bb_evBoxOk 2 ⟨1807, 2063, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_ev2_53 :
    lm3HiA11bb_evBoxOk 2 ⟨2063, 2304, 64, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiA11bb_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11bb_m11 lm3HiA11bb_m12 lm3HiA11bb_m22
      lm3HiA11bb_m11Col lm3HiA11bb_m12Col lm3HiA11bb_m22Col
      lm3HiA11bb_hsI lm3HiA11bb_hσI lm3HiA11bb_heI
      2 36 1 3 1 lm3HiA11bb_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_ev2_53 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
