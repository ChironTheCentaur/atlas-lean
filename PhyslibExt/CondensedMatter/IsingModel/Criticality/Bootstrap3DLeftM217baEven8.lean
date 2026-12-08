/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Even Continuum Chunk 8 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_ev16_0 :
    lm217ba_evBoxOk 16 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_1 :
    lm217ba_evBoxOk 16 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_2 :
    lm217ba_evBoxOk 16 ⟨36, 37, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_3 :
    lm217ba_evBoxOk 16 ⟨37, 38, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_4 :
    lm217ba_evBoxOk 16 ⟨76, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_5 :
    lm217ba_evBoxOk 16 ⟨77, 78, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_6 :
    lm217ba_evBoxOk 16 ⟨78, 79, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_7 :
    lm217ba_evBoxOk 16 ⟨79, 80, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_8 :
    lm217ba_evBoxOk 16 ⟨80, 81, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_9 :
    lm217ba_evBoxOk 16 ⟨81, 82, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_10 :
    lm217ba_evBoxOk 16 ⟨82, 83, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_11 :
    lm217ba_evBoxOk 16 ⟨83, 84, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_12 :
    lm217ba_evBoxOk 16 ⟨84, 85, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_13 :
    lm217ba_evBoxOk 16 ⟨85, 86, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_14 :
    lm217ba_evBoxOk 16 ⟨86, 87, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_15 :
    lm217ba_evBoxOk 16 ⟨87, 89, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_16 :
    lm217ba_evBoxOk 16 ⟨89, 91, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_17 :
    lm217ba_evBoxOk 16 ⟨91, 93, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_18 :
    lm217ba_evBoxOk 16 ⟨93, 95, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_19 :
    lm217ba_evBoxOk 16 ⟨95, 97, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_20 :
    lm217ba_evBoxOk 16 ⟨97, 99, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_21 :
    lm217ba_evBoxOk 16 ⟨99, 101, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_22 :
    lm217ba_evBoxOk 16 ⟨101, 103, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_23 :
    lm217ba_evBoxOk 16 ⟨103, 105, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_24 :
    lm217ba_evBoxOk 16 ⟨105, 109, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_25 :
    lm217ba_evBoxOk 16 ⟨109, 113, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_26 :
    lm217ba_evBoxOk 16 ⟨113, 117, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_27 :
    lm217ba_evBoxOk 16 ⟨117, 121, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_28 :
    lm217ba_evBoxOk 16 ⟨121, 125, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_29 :
    lm217ba_evBoxOk 16 ⟨125, 129, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_30 :
    lm217ba_evBoxOk 16 ⟨129, 133, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_31 :
    lm217ba_evBoxOk 16 ⟨133, 137, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_32 :
    lm217ba_evBoxOk 16 ⟨137, 141, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_33 :
    lm217ba_evBoxOk 16 ⟨141, 145, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_34 :
    lm217ba_evBoxOk 16 ⟨145, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_35 :
    lm217ba_evBoxOk 16 ⟨149, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev16_36 :
    lm217ba_evBoxOk 16 ⟨153, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm217ba_ev16_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_m11 lm217ba_m12 lm217ba_m22
      lm217ba_m11Col lm217ba_m12Col lm217ba_m22Col
      lm217ba_hsI lm217ba_hσI lm217ba_heI
      16 40 1 17 1 lm217ba_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev16_36 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
