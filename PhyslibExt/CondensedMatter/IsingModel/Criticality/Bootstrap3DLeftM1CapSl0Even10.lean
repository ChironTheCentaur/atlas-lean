/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Core

/-!
# Mixed Even Continuum Chunk 10 for `[0.501828125, 0.501875] x [1.0905, 1.1055]` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..26]` for `lm1CapSl0` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl0_ev22_0 :
    lm1CapSl0_evBoxOk 22 ⟨23, 24, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_1 :
    lm1CapSl0_evBoxOk 22 ⟨24, 25, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_2 :
    lm1CapSl0_evBoxOk 22 ⟨25, 26, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_3 :
    lm1CapSl0_evBoxOk 22 ⟨26, 27, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_4 :
    lm1CapSl0_evBoxOk 22 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_5 :
    lm1CapSl0_evBoxOk 22 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_6 :
    lm1CapSl0_evBoxOk 22 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_7 :
    lm1CapSl0_evBoxOk 22 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_8 :
    lm1CapSl0_evBoxOk 22 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_9 :
    lm1CapSl0_evBoxOk 22 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_10 :
    lm1CapSl0_evBoxOk 22 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_11 :
    lm1CapSl0_evBoxOk 22 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_12 :
    lm1CapSl0_evBoxOk 22 ⟨31, 32, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_13 :
    lm1CapSl0_evBoxOk 22 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_14 :
    lm1CapSl0_evBoxOk 22 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_15 :
    lm1CapSl0_evBoxOk 22 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_16 :
    lm1CapSl0_evBoxOk 22 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_17 :
    lm1CapSl0_evBoxOk 22 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_18 :
    lm1CapSl0_evBoxOk 22 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_19 :
    lm1CapSl0_evBoxOk 22 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev22_20 :
    lm1CapSl0_evBoxOk 22 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1CapSl0_ev22_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      22 40 1 23 1 lm1CapSl0_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev22_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl0_ev24_0 :
    lm1CapSl0_evBoxOk 24 ⟨25, 26, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_1 :
    lm1CapSl0_evBoxOk 24 ⟨26, 27, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_2 :
    lm1CapSl0_evBoxOk 24 ⟨27, 28, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_3 :
    lm1CapSl0_evBoxOk 24 ⟨28, 29, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_4 :
    lm1CapSl0_evBoxOk 24 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_5 :
    lm1CapSl0_evBoxOk 24 ⟨30, 31, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_6 :
    lm1CapSl0_evBoxOk 24 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_7 :
    lm1CapSl0_evBoxOk 24 ⟨63, 64, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_8 :
    lm1CapSl0_evBoxOk 24 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_9 :
    lm1CapSl0_evBoxOk 24 ⟨65, 67, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_10 :
    lm1CapSl0_evBoxOk 24 ⟨67, 69, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_11 :
    lm1CapSl0_evBoxOk 24 ⟨69, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_12 :
    lm1CapSl0_evBoxOk 24 ⟨71, 73, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_13 :
    lm1CapSl0_evBoxOk 24 ⟨73, 75, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_14 :
    lm1CapSl0_evBoxOk 24 ⟨75, 77, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev24_15 :
    lm1CapSl0_evBoxOk 24 ⟨77, 80, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm1CapSl0_ev24_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      24 40 1 25 1 lm1CapSl0_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev24_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl0_ev26_0 :
    lm1CapSl0_evBoxOk 26 ⟨27, 28, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_1 :
    lm1CapSl0_evBoxOk 26 ⟨28, 29, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_2 :
    lm1CapSl0_evBoxOk 26 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_3 :
    lm1CapSl0_evBoxOk 26 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_4 :
    lm1CapSl0_evBoxOk 26 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_5 :
    lm1CapSl0_evBoxOk 26 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_6 :
    lm1CapSl0_evBoxOk 26 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_7 :
    lm1CapSl0_evBoxOk 26 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_8 :
    lm1CapSl0_evBoxOk 26 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_9 :
    lm1CapSl0_evBoxOk 26 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_10 :
    lm1CapSl0_evBoxOk 26 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_11 :
    lm1CapSl0_evBoxOk 26 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev26_12 :
    lm1CapSl0_evBoxOk 26 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm1CapSl0_ev26_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      26 40 1 27 1 lm1CapSl0_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev26_12 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
