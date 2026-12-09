/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3aCore

/-!
# Mixed Even Continuum Chunk 9 for `[0.501828125, 0.501875] x [1.1355, 1.1450]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..22]` for `lm1CapSl3a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3a_ev20_0 :
    lm1CapSl3a_evBoxOk 20 ⟨21, 22, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_1 :
    lm1CapSl3a_evBoxOk 20 ⟨22, 23, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_2 :
    lm1CapSl3a_evBoxOk 20 ⟨23, 24, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_3 :
    lm1CapSl3a_evBoxOk 20 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_4 :
    lm1CapSl3a_evBoxOk 20 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_5 :
    lm1CapSl3a_evBoxOk 20 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_6 :
    lm1CapSl3a_evBoxOk 20 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_7 :
    lm1CapSl3a_evBoxOk 20 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_8 :
    lm1CapSl3a_evBoxOk 20 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_9 :
    lm1CapSl3a_evBoxOk 20 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_10 :
    lm1CapSl3a_evBoxOk 20 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_11 :
    lm1CapSl3a_evBoxOk 20 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_12 :
    lm1CapSl3a_evBoxOk 20 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_13 :
    lm1CapSl3a_evBoxOk 20 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_14 :
    lm1CapSl3a_evBoxOk 20 ⟨59, 61, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_15 :
    lm1CapSl3a_evBoxOk 20 ⟨61, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_16 :
    lm1CapSl3a_evBoxOk 20 ⟨63, 65, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_17 :
    lm1CapSl3a_evBoxOk 20 ⟨65, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_18 :
    lm1CapSl3a_evBoxOk 20 ⟨67, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_19 :
    lm1CapSl3a_evBoxOk 20 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_20 :
    lm1CapSl3a_evBoxOk 20 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_21 :
    lm1CapSl3a_evBoxOk 20 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_22 :
    lm1CapSl3a_evBoxOk 20 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev20_23 :
    lm1CapSl3a_evBoxOk 20 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1CapSl3a_ev20_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      20 40 1 21 1 lm1CapSl3a_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev20_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl3a_ev22_0 :
    lm1CapSl3a_evBoxOk 22 ⟨23, 24, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_1 :
    lm1CapSl3a_evBoxOk 22 ⟨24, 25, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_2 :
    lm1CapSl3a_evBoxOk 22 ⟨25, 26, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_3 :
    lm1CapSl3a_evBoxOk 22 ⟨26, 27, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_4 :
    lm1CapSl3a_evBoxOk 22 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_5 :
    lm1CapSl3a_evBoxOk 22 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_6 :
    lm1CapSl3a_evBoxOk 22 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_7 :
    lm1CapSl3a_evBoxOk 22 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_8 :
    lm1CapSl3a_evBoxOk 22 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_9 :
    lm1CapSl3a_evBoxOk 22 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_10 :
    lm1CapSl3a_evBoxOk 22 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_11 :
    lm1CapSl3a_evBoxOk 22 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_12 :
    lm1CapSl3a_evBoxOk 22 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_13 :
    lm1CapSl3a_evBoxOk 22 ⟨63, 65, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_14 :
    lm1CapSl3a_evBoxOk 22 ⟨65, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_15 :
    lm1CapSl3a_evBoxOk 22 ⟨67, 69, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_16 :
    lm1CapSl3a_evBoxOk 22 ⟨69, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_17 :
    lm1CapSl3a_evBoxOk 22 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_18 :
    lm1CapSl3a_evBoxOk 22 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_19 :
    lm1CapSl3a_evBoxOk 22 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev22_20 :
    lm1CapSl3a_evBoxOk 22 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1CapSl3a_ev22_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      22 40 1 23 1 lm1CapSl3a_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev22_20 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
