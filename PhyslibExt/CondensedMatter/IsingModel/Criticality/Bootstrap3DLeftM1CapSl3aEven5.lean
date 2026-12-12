/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3aCore

/-!
# Mixed Even Continuum Chunk 5 for `[0.501828125, 0.501875] x [1.1355, 1.1450]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `lm1CapSl3a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3a_ev10_0 :
    lm1CapSl3a_evBoxOk 10 ⟨44, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_1 :
    lm1CapSl3a_evBoxOk 10 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_2 :
    lm1CapSl3a_evBoxOk 10 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_3 :
    lm1CapSl3a_evBoxOk 10 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_4 :
    lm1CapSl3a_evBoxOk 10 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_5 :
    lm1CapSl3a_evBoxOk 10 ⟨49, 50, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_6 :
    lm1CapSl3a_evBoxOk 10 ⟨50, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_7 :
    lm1CapSl3a_evBoxOk 10 ⟨51, 52, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_8 :
    lm1CapSl3a_evBoxOk 10 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_9 :
    lm1CapSl3a_evBoxOk 10 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_10 :
    lm1CapSl3a_evBoxOk 10 ⟨54, 55, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_11 :
    lm1CapSl3a_evBoxOk 10 ⟨55, 56, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_12 :
    lm1CapSl3a_evBoxOk 10 ⟨56, 57, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_13 :
    lm1CapSl3a_evBoxOk 10 ⟨57, 58, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_14 :
    lm1CapSl3a_evBoxOk 10 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_15 :
    lm1CapSl3a_evBoxOk 10 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_16 :
    lm1CapSl3a_evBoxOk 10 ⟨60, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_17 :
    lm1CapSl3a_evBoxOk 10 ⟨61, 62, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_18 :
    lm1CapSl3a_evBoxOk 10 ⟨62, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_19 :
    lm1CapSl3a_evBoxOk 10 ⟨63, 64, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_20 :
    lm1CapSl3a_evBoxOk 10 ⟨64, 65, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_21 :
    lm1CapSl3a_evBoxOk 10 ⟨65, 66, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_22 :
    lm1CapSl3a_evBoxOk 10 ⟨33, 34, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_23 :
    lm1CapSl3a_evBoxOk 10 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_24 :
    lm1CapSl3a_evBoxOk 10 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_25 :
    lm1CapSl3a_evBoxOk 10 ⟨36, 37, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_26 :
    lm1CapSl3a_evBoxOk 10 ⟨37, 38, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_27 :
    lm1CapSl3a_evBoxOk 10 ⟨38, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_28 :
    lm1CapSl3a_evBoxOk 10 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_29 :
    lm1CapSl3a_evBoxOk 10 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_30 :
    lm1CapSl3a_evBoxOk 10 ⟨41, 42, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_31 :
    lm1CapSl3a_evBoxOk 10 ⟨42, 43, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_32 :
    lm1CapSl3a_evBoxOk 10 ⟨43, 44, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_33 :
    lm1CapSl3a_evBoxOk 10 ⟨22, 23, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_34 :
    lm1CapSl3a_evBoxOk 10 ⟨23, 24, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_35 :
    lm1CapSl3a_evBoxOk 10 ⟨24, 25, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_36 :
    lm1CapSl3a_evBoxOk 10 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_37 :
    lm1CapSl3a_evBoxOk 10 ⟨26, 27, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_38 :
    lm1CapSl3a_evBoxOk 10 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_39 :
    lm1CapSl3a_evBoxOk 10 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_40 :
    lm1CapSl3a_evBoxOk 10 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_41 :
    lm1CapSl3a_evBoxOk 10 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_42 :
    lm1CapSl3a_evBoxOk 10 ⟨31, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_43 :
    lm1CapSl3a_evBoxOk 10 ⟨32, 33, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_44 :
    lm1CapSl3a_evBoxOk 10 ⟨33, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_45 :
    lm1CapSl3a_evBoxOk 10 ⟨34, 35, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_46 :
    lm1CapSl3a_evBoxOk 10 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_47 :
    lm1CapSl3a_evBoxOk 10 ⟨36, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev10_48 :
    lm1CapSl3a_evBoxOk 10 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1CapSl3a_ev10_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      10 40 1 11 1 lm1CapSl3a_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev10_48 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
