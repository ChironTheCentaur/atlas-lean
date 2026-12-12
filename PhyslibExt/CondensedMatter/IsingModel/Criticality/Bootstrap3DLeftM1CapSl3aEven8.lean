/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3aCore

/-!
# Mixed Even Continuum Chunk 8 for `[0.501828125, 0.501875] x [1.1355, 1.1450]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..18]` for `lm1CapSl3a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3a_ev16_0 :
    lm1CapSl3a_evBoxOk 16 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_1 :
    lm1CapSl3a_evBoxOk 16 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_2 :
    lm1CapSl3a_evBoxOk 16 ⟨36, 37, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_3 :
    lm1CapSl3a_evBoxOk 16 ⟨37, 38, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_4 :
    lm1CapSl3a_evBoxOk 16 ⟨38, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_5 :
    lm1CapSl3a_evBoxOk 16 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_6 :
    lm1CapSl3a_evBoxOk 16 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_7 :
    lm1CapSl3a_evBoxOk 16 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_8 :
    lm1CapSl3a_evBoxOk 16 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_9 :
    lm1CapSl3a_evBoxOk 16 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_10 :
    lm1CapSl3a_evBoxOk 16 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_11 :
    lm1CapSl3a_evBoxOk 16 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_12 :
    lm1CapSl3a_evBoxOk 16 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_13 :
    lm1CapSl3a_evBoxOk 16 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_14 :
    lm1CapSl3a_evBoxOk 16 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_15 :
    lm1CapSl3a_evBoxOk 16 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_16 :
    lm1CapSl3a_evBoxOk 16 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_17 :
    lm1CapSl3a_evBoxOk 16 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_18 :
    lm1CapSl3a_evBoxOk 16 ⟨26, 27, 1, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_19 :
    lm1CapSl3a_evBoxOk 16 ⟨27, 28, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_20 :
    lm1CapSl3a_evBoxOk 16 ⟨28, 29, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_21 :
    lm1CapSl3a_evBoxOk 16 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_22 :
    lm1CapSl3a_evBoxOk 16 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_23 :
    lm1CapSl3a_evBoxOk 16 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_24 :
    lm1CapSl3a_evBoxOk 16 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_25 :
    lm1CapSl3a_evBoxOk 16 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_26 :
    lm1CapSl3a_evBoxOk 16 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_27 :
    lm1CapSl3a_evBoxOk 16 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_28 :
    lm1CapSl3a_evBoxOk 16 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_29 :
    lm1CapSl3a_evBoxOk 16 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev16_30 :
    lm1CapSl3a_evBoxOk 16 ⟨38, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm1CapSl3a_ev16_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      16 40 1 17 1 lm1CapSl3a_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev16_30 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl3a_ev18_0 :
    lm1CapSl3a_evBoxOk 18 ⟨38, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_1 :
    lm1CapSl3a_evBoxOk 18 ⟨39, 40, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_2 :
    lm1CapSl3a_evBoxOk 18 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_3 :
    lm1CapSl3a_evBoxOk 18 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_4 :
    lm1CapSl3a_evBoxOk 18 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_5 :
    lm1CapSl3a_evBoxOk 18 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_6 :
    lm1CapSl3a_evBoxOk 18 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_7 :
    lm1CapSl3a_evBoxOk 18 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_8 :
    lm1CapSl3a_evBoxOk 18 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_9 :
    lm1CapSl3a_evBoxOk 18 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_10 :
    lm1CapSl3a_evBoxOk 18 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_11 :
    lm1CapSl3a_evBoxOk 18 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_12 :
    lm1CapSl3a_evBoxOk 18 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_13 :
    lm1CapSl3a_evBoxOk 18 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_14 :
    lm1CapSl3a_evBoxOk 18 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_15 :
    lm1CapSl3a_evBoxOk 18 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_16 :
    lm1CapSl3a_evBoxOk 18 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_17 :
    lm1CapSl3a_evBoxOk 18 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_18 :
    lm1CapSl3a_evBoxOk 18 ⟨28, 29, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_19 :
    lm1CapSl3a_evBoxOk 18 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_20 :
    lm1CapSl3a_evBoxOk 18 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_21 :
    lm1CapSl3a_evBoxOk 18 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_22 :
    lm1CapSl3a_evBoxOk 18 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_23 :
    lm1CapSl3a_evBoxOk 18 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_24 :
    lm1CapSl3a_evBoxOk 18 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_25 :
    lm1CapSl3a_evBoxOk 18 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_26 :
    lm1CapSl3a_evBoxOk 18 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_27 :
    lm1CapSl3a_evBoxOk 18 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_28 :
    lm1CapSl3a_evBoxOk 18 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev18_29 :
    lm1CapSl3a_evBoxOk 18 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1CapSl3a_ev18_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      18 40 1 19 1 lm1CapSl3a_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev18_29 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
