/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B01abCore

/-!
# Mixed Even Chunk 8 for `[0.517,0.5184]x[1.2675,1.269]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `b3b_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_01ab_ev16_0 :
    b3b_01ab_evBoxOk 16 ⟨68, 69, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_1 :
    b3b_01ab_evBoxOk 16 ⟨69, 70, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_2 :
    b3b_01ab_evBoxOk 16 ⟨35, 36, 2, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_3 :
    b3b_01ab_evBoxOk 16 ⟨36, 37, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_4 :
    b3b_01ab_evBoxOk 16 ⟨37, 38, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_5 :
    b3b_01ab_evBoxOk 16 ⟨38, 39, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_6 :
    b3b_01ab_evBoxOk 16 ⟨39, 40, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_7 :
    b3b_01ab_evBoxOk 16 ⟨40, 41, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_8 :
    b3b_01ab_evBoxOk 16 ⟨41, 42, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_9 :
    b3b_01ab_evBoxOk 16 ⟨42, 43, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_10 :
    b3b_01ab_evBoxOk 16 ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_11 :
    b3b_01ab_evBoxOk 16 ⟨44, 45, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_12 :
    b3b_01ab_evBoxOk 16 ⟨45, 46, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_13 :
    b3b_01ab_evBoxOk 16 ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_14 :
    b3b_01ab_evBoxOk 16 ⟨47, 48, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_15 :
    b3b_01ab_evBoxOk 16 ⟨48, 49, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_16 :
    b3b_01ab_evBoxOk 16 ⟨49, 50, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_17 :
    b3b_01ab_evBoxOk 16 ⟨50, 51, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_18 :
    b3b_01ab_evBoxOk 16 ⟨51, 52, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_19 :
    b3b_01ab_evBoxOk 16 ⟨52, 53, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_20 :
    b3b_01ab_evBoxOk 16 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_21 :
    b3b_01ab_evBoxOk 16 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_22 :
    b3b_01ab_evBoxOk 16 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_23 :
    b3b_01ab_evBoxOk 16 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_24 :
    b3b_01ab_evBoxOk 16 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_25 :
    b3b_01ab_evBoxOk 16 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_26 :
    b3b_01ab_evBoxOk 16 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_27 :
    b3b_01ab_evBoxOk 16 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_28 :
    b3b_01ab_evBoxOk 16 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_29 :
    b3b_01ab_evBoxOk 16 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_30 :
    b3b_01ab_evBoxOk 16 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_31 :
    b3b_01ab_evBoxOk 16 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_32 :
    b3b_01ab_evBoxOk 16 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_33 :
    b3b_01ab_evBoxOk 16 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_34 :
    b3b_01ab_evBoxOk 16 ⟨67, 68, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_35 :
    b3b_01ab_evBoxOk 16 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_36 :
    b3b_01ab_evBoxOk 16 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_37 :
    b3b_01ab_evBoxOk 16 ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_38 :
    b3b_01ab_evBoxOk 16 ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_39 :
    b3b_01ab_evBoxOk 16 ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_40 :
    b3b_01ab_evBoxOk 16 ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_41 :
    b3b_01ab_evBoxOk 16 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_42 :
    b3b_01ab_evBoxOk 16 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_43 :
    b3b_01ab_evBoxOk 16 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_44 :
    b3b_01ab_evBoxOk 16 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_45 :
    b3b_01ab_evBoxOk 16 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_46 :
    b3b_01ab_evBoxOk 16 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_47 :
    b3b_01ab_evBoxOk 16 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_48 :
    b3b_01ab_evBoxOk 16 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev16_49 :
    b3b_01ab_evBoxOk 16 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b3b_01ab_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      16 48 1 17 1 b3b_01ab_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev16_49 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
