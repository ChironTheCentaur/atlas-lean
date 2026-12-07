/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0bbaCore

/-!
# Mixed Even Continuum (Final) for `[0.5060, 0.5090] x [0.6813, 0.6906]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..10]` for `lm3LoAT0bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoAT0bba_ev0_0 :
    lm3LoAT0bba_evBoxOk 0 ⟨48, 49, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_1 :
    lm3LoAT0bba_evBoxOk 0 ⟨49, 51, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_2 :
    lm3LoAT0bba_evBoxOk 0 ⟨51, 55, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_3 :
    lm3LoAT0bba_evBoxOk 0 ⟨55, 59, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_4 :
    lm3LoAT0bba_evBoxOk 0 ⟨59, 63, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_5 :
    lm3LoAT0bba_evBoxOk 0 ⟨63, 67, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_6 :
    lm3LoAT0bba_evBoxOk 0 ⟨67, 69, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_7 :
    lm3LoAT0bba_evBoxOk 0 ⟨69, 71, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_8 :
    lm3LoAT0bba_evBoxOk 0 ⟨71, 73, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_9 :
    lm3LoAT0bba_evBoxOk 0 ⟨73, 75, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_10 :
    lm3LoAT0bba_evBoxOk 0 ⟨75, 79, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_11 :
    lm3LoAT0bba_evBoxOk 0 ⟨79, 83, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_12 :
    lm3LoAT0bba_evBoxOk 0 ⟨83, 87, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_13 :
    lm3LoAT0bba_evBoxOk 0 ⟨87, 95, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_14 :
    lm3LoAT0bba_evBoxOk 0 ⟨95, 103, 16, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_15 :
    lm3LoAT0bba_evBoxOk 0 ⟨103, 111, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_16 :
    lm3LoAT0bba_evBoxOk 0 ⟨111, 127, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_17 :
    lm3LoAT0bba_evBoxOk 0 ⟨127, 143, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_18 :
    lm3LoAT0bba_evBoxOk 0 ⟨143, 159, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_19 :
    lm3LoAT0bba_evBoxOk 0 ⟨159, 175, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_20 :
    lm3LoAT0bba_evBoxOk 0 ⟨175, 192, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bba_m11 lm3LoAT0bba_m12 lm3LoAT0bba_m22
      lm3LoAT0bba_m11Col lm3LoAT0bba_m12Col lm3LoAT0bba_m22Col
      lm3LoAT0bba_hsI lm3LoAT0bba_hσI lm3LoAT0bba_heI
      0 12 1 3 1 lm3LoAT0bba_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev0_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bba_ev2_0 :
    lm3LoAT0bba_evBoxOk 2 ⟨48, 49, 16, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_1 :
    lm3LoAT0bba_evBoxOk 2 ⟨49, 51, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_2 :
    lm3LoAT0bba_evBoxOk 2 ⟨51, 53, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_3 :
    lm3LoAT0bba_evBoxOk 2 ⟨53, 57, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_4 :
    lm3LoAT0bba_evBoxOk 2 ⟨57, 61, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_5 :
    lm3LoAT0bba_evBoxOk 2 ⟨61, 65, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_6 :
    lm3LoAT0bba_evBoxOk 2 ⟨65, 69, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_7 :
    lm3LoAT0bba_evBoxOk 2 ⟨69, 71, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_8 :
    lm3LoAT0bba_evBoxOk 2 ⟨71, 73, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_9 :
    lm3LoAT0bba_evBoxOk 2 ⟨73, 75, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_10 :
    lm3LoAT0bba_evBoxOk 2 ⟨75, 77, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_11 :
    lm3LoAT0bba_evBoxOk 2 ⟨77, 81, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_12 :
    lm3LoAT0bba_evBoxOk 2 ⟨81, 85, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_13 :
    lm3LoAT0bba_evBoxOk 2 ⟨85, 89, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_14 :
    lm3LoAT0bba_evBoxOk 2 ⟨89, 97, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_15 :
    lm3LoAT0bba_evBoxOk 2 ⟨97, 105, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_16 :
    lm3LoAT0bba_evBoxOk 2 ⟨105, 113, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_17 :
    lm3LoAT0bba_evBoxOk 2 ⟨113, 121, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_18 :
    lm3LoAT0bba_evBoxOk 2 ⟨121, 137, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_19 :
    lm3LoAT0bba_evBoxOk 2 ⟨137, 153, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_20 :
    lm3LoAT0bba_evBoxOk 2 ⟨153, 169, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_21 :
    lm3LoAT0bba_evBoxOk 2 ⟨169, 192, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bba_m11 lm3LoAT0bba_m12 lm3LoAT0bba_m22
      lm3LoAT0bba_m11Col lm3LoAT0bba_m12Col lm3LoAT0bba_m22Col
      lm3LoAT0bba_hsI lm3LoAT0bba_hσI lm3LoAT0bba_heI
      2 12 1 3 1 lm3LoAT0bba_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev2_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bba_ev4_0 :
    lm3LoAT0bba_evBoxOk 4 ⟨80, 81, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_1 :
    lm3LoAT0bba_evBoxOk 4 ⟨81, 83, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_2 :
    lm3LoAT0bba_evBoxOk 4 ⟨83, 85, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_3 :
    lm3LoAT0bba_evBoxOk 4 ⟨85, 89, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_4 :
    lm3LoAT0bba_evBoxOk 4 ⟨89, 93, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_5 :
    lm3LoAT0bba_evBoxOk 4 ⟨93, 97, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_6 :
    lm3LoAT0bba_evBoxOk 4 ⟨97, 105, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_7 :
    lm3LoAT0bba_evBoxOk 4 ⟨105, 113, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_8 :
    lm3LoAT0bba_evBoxOk 4 ⟨113, 121, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_9 :
    lm3LoAT0bba_evBoxOk 4 ⟨121, 137, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_10 :
    lm3LoAT0bba_evBoxOk 4 ⟨137, 153, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_11 :
    lm3LoAT0bba_evBoxOk 4 ⟨153, 169, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_12 :
    lm3LoAT0bba_evBoxOk 4 ⟨169, 192, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bba_m11 lm3LoAT0bba_m12 lm3LoAT0bba_m22
      lm3LoAT0bba_m11Col lm3LoAT0bba_m12Col lm3LoAT0bba_m22Col
      lm3LoAT0bba_hsI lm3LoAT0bba_hσI lm3LoAT0bba_heI
      4 12 1 5 1 lm3LoAT0bba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev4_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bba_ev6_0 :
    lm3LoAT0bba_evBoxOk 6 ⟨14, 15, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev6_1 :
    lm3LoAT0bba_evBoxOk 6 ⟨15, 16, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev6_2 :
    lm3LoAT0bba_evBoxOk 6 ⟨16, 17, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev6_3 :
    lm3LoAT0bba_evBoxOk 6 ⟨17, 19, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev6_4 :
    lm3LoAT0bba_evBoxOk 6 ⟨19, 21, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev6_5 :
    lm3LoAT0bba_evBoxOk 6 ⟨21, 24, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bba_m11 lm3LoAT0bba_m12 lm3LoAT0bba_m22
      lm3LoAT0bba_m11Col lm3LoAT0bba_m12Col lm3LoAT0bba_m22Col
      lm3LoAT0bba_hsI lm3LoAT0bba_hσI lm3LoAT0bba_heI
      6 12 1 7 1 lm3LoAT0bba_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev6_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bba_ev8_0 :
    lm3LoAT0bba_evBoxOk 8 ⟨18, 19, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev8_1 :
    lm3LoAT0bba_evBoxOk 8 ⟨19, 21, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev8_2 :
    lm3LoAT0bba_evBoxOk 8 ⟨21, 24, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bba_m11 lm3LoAT0bba_m12 lm3LoAT0bba_m22
      lm3LoAT0bba_m11Col lm3LoAT0bba_m12Col lm3LoAT0bba_m22Col
      lm3LoAT0bba_hsI lm3LoAT0bba_hσI lm3LoAT0bba_heI
      8 12 1 9 1 lm3LoAT0bba_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev8_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bba_ev10_0 :
    lm3LoAT0bba_evBoxOk 10 ⟨11, 12, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bba_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bba_m11 lm3LoAT0bba_m12 lm3LoAT0bba_m22
      lm3LoAT0bba_m11Col lm3LoAT0bba_m12Col lm3LoAT0bba_m22Col
      lm3LoAT0bba_hsI lm3LoAT0bba_hσI lm3LoAT0bba_heI
      10 12 1 11 1 lm3LoAT0bba_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bba_ev10_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm3LoAT0bba_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bba_m11 lm3LoAT0bba_m12 lm3LoAT0bba_m22
      lm3LoAT0bba_m11Col lm3LoAT0bba_m12Col lm3LoAT0bba_m22Col
      4048 4072 5450 5525 8000
      12 1 lm3LoAT0bba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm3LoAT0bba_ev0_ok
  | 1 => exact lm3LoAT0bba_ev2_ok
  | 2 => exact lm3LoAT0bba_ev4_ok
  | 3 => exact lm3LoAT0bba_ev6_ok
  | 4 => exact lm3LoAT0bba_ev8_ok
  | 5 => exact lm3LoAT0bba_ev10_ok
  | _ + 6 => simp [lm3LoAT0bba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
