/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03bbCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5060, 0.5090] x [0.8875, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3LoB03bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB03bb_ev2_0 :
    lm3LoB03bb_evBoxOk 2 ⟨384, 385, 128, 11, 7, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_1 :
    lm3LoB03bb_evBoxOk 2 ⟨385, 387, 128, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_2 :
    lm3LoB03bb_evBoxOk 2 ⟨387, 391, 128, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_3 :
    lm3LoB03bb_evBoxOk 2 ⟨391, 399, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_4 :
    lm3LoB03bb_evBoxOk 2 ⟨399, 415, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_5 :
    lm3LoB03bb_evBoxOk 2 ⟨415, 431, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_6 :
    lm3LoB03bb_evBoxOk 2 ⟨431, 447, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_7 :
    lm3LoB03bb_evBoxOk 2 ⟨447, 463, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_8 :
    lm3LoB03bb_evBoxOk 2 ⟨463, 495, 128, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_9 :
    lm3LoB03bb_evBoxOk 2 ⟨495, 527, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_10 :
    lm3LoB03bb_evBoxOk 2 ⟨527, 559, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_11 :
    lm3LoB03bb_evBoxOk 2 ⟨559, 591, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_12 :
    lm3LoB03bb_evBoxOk 2 ⟨591, 607, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_13 :
    lm3LoB03bb_evBoxOk 2 ⟨607, 623, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_14 :
    lm3LoB03bb_evBoxOk 2 ⟨623, 639, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_15 :
    lm3LoB03bb_evBoxOk 2 ⟨639, 655, 128, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_16 :
    lm3LoB03bb_evBoxOk 2 ⟨655, 663, 128, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_17 :
    lm3LoB03bb_evBoxOk 2 ⟨663, 671, 128, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_18 :
    lm3LoB03bb_evBoxOk 2 ⟨671, 675, 128, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_19 :
    lm3LoB03bb_evBoxOk 2 ⟨675, 679, 128, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_20 :
    lm3LoB03bb_evBoxOk 2 ⟨679, 683, 128, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_21 :
    lm3LoB03bb_evBoxOk 2 ⟨683, 691, 128, 10, 6, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_22 :
    lm3LoB03bb_evBoxOk 2 ⟨691, 699, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_23 :
    lm3LoB03bb_evBoxOk 2 ⟨699, 707, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_24 :
    lm3LoB03bb_evBoxOk 2 ⟨707, 723, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_25 :
    lm3LoB03bb_evBoxOk 2 ⟨723, 739, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_26 :
    lm3LoB03bb_evBoxOk 2 ⟨739, 755, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_27 :
    lm3LoB03bb_evBoxOk 2 ⟨755, 787, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_28 :
    lm3LoB03bb_evBoxOk 2 ⟨787, 819, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_29 :
    lm3LoB03bb_evBoxOk 2 ⟨819, 851, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_30 :
    lm3LoB03bb_evBoxOk 2 ⟨851, 883, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_31 :
    lm3LoB03bb_evBoxOk 2 ⟨883, 947, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_32 :
    lm3LoB03bb_evBoxOk 2 ⟨947, 1011, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_33 :
    lm3LoB03bb_evBoxOk 2 ⟨1011, 1075, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_34 :
    lm3LoB03bb_evBoxOk 2 ⟨1075, 1139, 128, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_35 :
    lm3LoB03bb_evBoxOk 2 ⟨1139, 1203, 128, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_36 :
    lm3LoB03bb_evBoxOk 2 ⟨1203, 1267, 128, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_37 :
    lm3LoB03bb_evBoxOk 2 ⟨1267, 1331, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_38 :
    lm3LoB03bb_evBoxOk 2 ⟨1331, 1395, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_39 :
    lm3LoB03bb_evBoxOk 2 ⟨1395, 1523, 128, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_40 :
    lm3LoB03bb_evBoxOk 2 ⟨1523, 1651, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_41 :
    lm3LoB03bb_evBoxOk 2 ⟨1651, 1779, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_42 :
    lm3LoB03bb_evBoxOk 2 ⟨1779, 1907, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_43 :
    lm3LoB03bb_evBoxOk 2 ⟨1907, 2035, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_44 :
    lm3LoB03bb_evBoxOk 2 ⟨2035, 2163, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_45 :
    lm3LoB03bb_evBoxOk 2 ⟨2163, 2291, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_46 :
    lm3LoB03bb_evBoxOk 2 ⟨2291, 2419, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_47 :
    lm3LoB03bb_evBoxOk 2 ⟨2419, 2547, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_48 :
    lm3LoB03bb_evBoxOk 2 ⟨2547, 2675, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_49 :
    lm3LoB03bb_evBoxOk 2 ⟨2675, 2931, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev2_50 :
    lm3LoB03bb_evBoxOk 2 ⟨2931, 3072, 128, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB03bb_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03bb_m11 lm3LoB03bb_m12 lm3LoB03bb_m22
      lm3LoB03bb_m11Col lm3LoB03bb_m12Col lm3LoB03bb_m22Col
      lm3LoB03bb_hsI lm3LoB03bb_hσI lm3LoB03bb_heI
      2 24 1 3 1 lm3LoB03bb_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev2_50 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
