/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03bbCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5120, 0.5145] x [0.8875, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm6LoB03bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB03bb_ev2_0 :
    lm6LoB03bb_evBoxOk 2 ⟨192, 193, 64, 9, 8, 2⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_1 :
    lm6LoB03bb_evBoxOk 2 ⟨193, 195, 64, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_2 :
    lm6LoB03bb_evBoxOk 2 ⟨195, 199, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_3 :
    lm6LoB03bb_evBoxOk 2 ⟨199, 207, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_4 :
    lm6LoB03bb_evBoxOk 2 ⟨207, 215, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_5 :
    lm6LoB03bb_evBoxOk 2 ⟨215, 223, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_6 :
    lm6LoB03bb_evBoxOk 2 ⟨223, 231, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_7 :
    lm6LoB03bb_evBoxOk 2 ⟨231, 247, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_8 :
    lm6LoB03bb_evBoxOk 2 ⟨247, 263, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_9 :
    lm6LoB03bb_evBoxOk 2 ⟨263, 279, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_10 :
    lm6LoB03bb_evBoxOk 2 ⟨279, 295, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_11 :
    lm6LoB03bb_evBoxOk 2 ⟨295, 303, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_12 :
    lm6LoB03bb_evBoxOk 2 ⟨303, 311, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_13 :
    lm6LoB03bb_evBoxOk 2 ⟨311, 319, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_14 :
    lm6LoB03bb_evBoxOk 2 ⟨319, 327, 64, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_15 :
    lm6LoB03bb_evBoxOk 2 ⟨327, 331, 64, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_16 :
    lm6LoB03bb_evBoxOk 2 ⟨331, 335, 64, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_17 :
    lm6LoB03bb_evBoxOk 2 ⟨335, 337, 64, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_18 :
    lm6LoB03bb_evBoxOk 2 ⟨337, 339, 64, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_19 :
    lm6LoB03bb_evBoxOk 2 ⟨339, 341, 64, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_20 :
    lm6LoB03bb_evBoxOk 2 ⟨341, 345, 64, 8, 6, 2⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_21 :
    lm6LoB03bb_evBoxOk 2 ⟨345, 349, 64, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_22 :
    lm6LoB03bb_evBoxOk 2 ⟨349, 353, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_23 :
    lm6LoB03bb_evBoxOk 2 ⟨353, 361, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_24 :
    lm6LoB03bb_evBoxOk 2 ⟨361, 369, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_25 :
    lm6LoB03bb_evBoxOk 2 ⟨369, 377, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_26 :
    lm6LoB03bb_evBoxOk 2 ⟨377, 393, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_27 :
    lm6LoB03bb_evBoxOk 2 ⟨393, 409, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_28 :
    lm6LoB03bb_evBoxOk 2 ⟨409, 425, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_29 :
    lm6LoB03bb_evBoxOk 2 ⟨425, 441, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_30 :
    lm6LoB03bb_evBoxOk 2 ⟨441, 457, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_31 :
    lm6LoB03bb_evBoxOk 2 ⟨457, 489, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_32 :
    lm6LoB03bb_evBoxOk 2 ⟨489, 521, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_33 :
    lm6LoB03bb_evBoxOk 2 ⟨521, 553, 64, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_34 :
    lm6LoB03bb_evBoxOk 2 ⟨553, 585, 64, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_35 :
    lm6LoB03bb_evBoxOk 2 ⟨585, 617, 64, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_36 :
    lm6LoB03bb_evBoxOk 2 ⟨617, 649, 64, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_37 :
    lm6LoB03bb_evBoxOk 2 ⟨649, 681, 64, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_38 :
    lm6LoB03bb_evBoxOk 2 ⟨681, 713, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_39 :
    lm6LoB03bb_evBoxOk 2 ⟨713, 745, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_40 :
    lm6LoB03bb_evBoxOk 2 ⟨745, 809, 64, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_41 :
    lm6LoB03bb_evBoxOk 2 ⟨809, 873, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_42 :
    lm6LoB03bb_evBoxOk 2 ⟨873, 937, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_43 :
    lm6LoB03bb_evBoxOk 2 ⟨937, 1001, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_44 :
    lm6LoB03bb_evBoxOk 2 ⟨1001, 1065, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_45 :
    lm6LoB03bb_evBoxOk 2 ⟨1065, 1129, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_46 :
    lm6LoB03bb_evBoxOk 2 ⟨1129, 1193, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev2_47 :
    lm6LoB03bb_evBoxOk 2 ⟨1193, 1280, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB03bb_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB03bb_m11 lm6LoB03bb_m12 lm6LoB03bb_m22
      lm6LoB03bb_m11Col lm6LoB03bb_m12Col lm6LoB03bb_m22Col
      lm6LoB03bb_hsI lm6LoB03bb_hσI lm6LoB03bb_heI
      2 20 1 3 1 lm6LoB03bb_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev2_47 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
