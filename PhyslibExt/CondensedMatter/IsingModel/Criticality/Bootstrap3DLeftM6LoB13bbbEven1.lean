/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13bbbCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5145, 0.5170] x [0.8938, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm6LoB13bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB13bbb_ev2_0 :
    lm6LoB13bbb_evBoxOk 2 ⟨384, 385, 128, 9, 7, 2⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_1 :
    lm6LoB13bbb_evBoxOk 2 ⟨385, 387, 128, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_2 :
    lm6LoB13bbb_evBoxOk 2 ⟨387, 391, 128, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_3 :
    lm6LoB13bbb_evBoxOk 2 ⟨391, 399, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_4 :
    lm6LoB13bbb_evBoxOk 2 ⟨399, 415, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_5 :
    lm6LoB13bbb_evBoxOk 2 ⟨415, 431, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_6 :
    lm6LoB13bbb_evBoxOk 2 ⟨431, 447, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_7 :
    lm6LoB13bbb_evBoxOk 2 ⟨447, 463, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_8 :
    lm6LoB13bbb_evBoxOk 2 ⟨463, 495, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_9 :
    lm6LoB13bbb_evBoxOk 2 ⟨495, 527, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_10 :
    lm6LoB13bbb_evBoxOk 2 ⟨527, 559, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_11 :
    lm6LoB13bbb_evBoxOk 2 ⟨559, 591, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_12 :
    lm6LoB13bbb_evBoxOk 2 ⟨591, 607, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_13 :
    lm6LoB13bbb_evBoxOk 2 ⟨607, 623, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_14 :
    lm6LoB13bbb_evBoxOk 2 ⟨623, 639, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_15 :
    lm6LoB13bbb_evBoxOk 2 ⟨639, 655, 128, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_16 :
    lm6LoB13bbb_evBoxOk 2 ⟨655, 663, 128, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_17 :
    lm6LoB13bbb_evBoxOk 2 ⟨663, 671, 128, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_18 :
    lm6LoB13bbb_evBoxOk 2 ⟨671, 675, 128, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_19 :
    lm6LoB13bbb_evBoxOk 2 ⟨675, 679, 128, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_20 :
    lm6LoB13bbb_evBoxOk 2 ⟨679, 683, 128, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_21 :
    lm6LoB13bbb_evBoxOk 2 ⟨683, 687, 128, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_22 :
    lm6LoB13bbb_evBoxOk 2 ⟨687, 695, 128, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_23 :
    lm6LoB13bbb_evBoxOk 2 ⟨695, 703, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_24 :
    lm6LoB13bbb_evBoxOk 2 ⟨703, 719, 128, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_25 :
    lm6LoB13bbb_evBoxOk 2 ⟨719, 735, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_26 :
    lm6LoB13bbb_evBoxOk 2 ⟨735, 751, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_27 :
    lm6LoB13bbb_evBoxOk 2 ⟨751, 783, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_28 :
    lm6LoB13bbb_evBoxOk 2 ⟨783, 815, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_29 :
    lm6LoB13bbb_evBoxOk 2 ⟨815, 847, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_30 :
    lm6LoB13bbb_evBoxOk 2 ⟨847, 879, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_31 :
    lm6LoB13bbb_evBoxOk 2 ⟨879, 911, 128, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_32 :
    lm6LoB13bbb_evBoxOk 2 ⟨911, 975, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_33 :
    lm6LoB13bbb_evBoxOk 2 ⟨975, 1039, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_34 :
    lm6LoB13bbb_evBoxOk 2 ⟨1039, 1103, 128, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_35 :
    lm6LoB13bbb_evBoxOk 2 ⟨1103, 1167, 128, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_36 :
    lm6LoB13bbb_evBoxOk 2 ⟨1167, 1231, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_37 :
    lm6LoB13bbb_evBoxOk 2 ⟨1231, 1295, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_38 :
    lm6LoB13bbb_evBoxOk 2 ⟨1295, 1359, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_39 :
    lm6LoB13bbb_evBoxOk 2 ⟨1359, 1423, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_40 :
    lm6LoB13bbb_evBoxOk 2 ⟨1423, 1487, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_41 :
    lm6LoB13bbb_evBoxOk 2 ⟨1487, 1615, 128, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_42 :
    lm6LoB13bbb_evBoxOk 2 ⟨1615, 1743, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_43 :
    lm6LoB13bbb_evBoxOk 2 ⟨1743, 1871, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_44 :
    lm6LoB13bbb_evBoxOk 2 ⟨1871, 1999, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_45 :
    lm6LoB13bbb_evBoxOk 2 ⟨1999, 2127, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_46 :
    lm6LoB13bbb_evBoxOk 2 ⟨2127, 2255, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_47 :
    lm6LoB13bbb_evBoxOk 2 ⟨2255, 2383, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev2_48 :
    lm6LoB13bbb_evBoxOk 2 ⟨2383, 2560, 128, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB13bbb_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_m11 lm6LoB13bbb_m12 lm6LoB13bbb_m22
      lm6LoB13bbb_m11Col lm6LoB13bbb_m12Col lm6LoB13bbb_m22Col
      lm6LoB13bbb_hsI lm6LoB13bbb_hσI lm6LoB13bbb_heI
      2 20 1 3 1 lm6LoB13bbb_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev2_48 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
