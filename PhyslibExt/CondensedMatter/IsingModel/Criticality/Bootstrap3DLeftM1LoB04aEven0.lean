/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB04aCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5000, 0.5030] x [0.8500, 0.8750]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..6]` for `lm1LoB04a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB04a_ev0_0 :
    lm1LoB04a_evBoxOk 0 ⟨24, 25, 8, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_1 :
    lm1LoB04a_evBoxOk 0 ⟨25, 26, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_2 :
    lm1LoB04a_evBoxOk 0 ⟨26, 27, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_3 :
    lm1LoB04a_evBoxOk 0 ⟨27, 29, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_4 :
    lm1LoB04a_evBoxOk 0 ⟨29, 31, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_5 :
    lm1LoB04a_evBoxOk 0 ⟨31, 33, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_6 :
    lm1LoB04a_evBoxOk 0 ⟨33, 35, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_7 :
    lm1LoB04a_evBoxOk 0 ⟨35, 37, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_8 :
    lm1LoB04a_evBoxOk 0 ⟨37, 39, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_9 :
    lm1LoB04a_evBoxOk 0 ⟨39, 41, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_10 :
    lm1LoB04a_evBoxOk 0 ⟨41, 43, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_11 :
    lm1LoB04a_evBoxOk 0 ⟨43, 45, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_12 :
    lm1LoB04a_evBoxOk 0 ⟨45, 47, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_13 :
    lm1LoB04a_evBoxOk 0 ⟨47, 49, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_14 :
    lm1LoB04a_evBoxOk 0 ⟨49, 53, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_15 :
    lm1LoB04a_evBoxOk 0 ⟨53, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_16 :
    lm1LoB04a_evBoxOk 0 ⟨57, 61, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_17 :
    lm1LoB04a_evBoxOk 0 ⟨61, 65, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_18 :
    lm1LoB04a_evBoxOk 0 ⟨65, 69, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_19 :
    lm1LoB04a_evBoxOk 0 ⟨69, 73, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_20 :
    lm1LoB04a_evBoxOk 0 ⟨73, 81, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_21 :
    lm1LoB04a_evBoxOk 0 ⟨81, 89, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_22 :
    lm1LoB04a_evBoxOk 0 ⟨89, 97, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_23 :
    lm1LoB04a_evBoxOk 0 ⟨97, 105, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_24 :
    lm1LoB04a_evBoxOk 0 ⟨105, 113, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_25 :
    lm1LoB04a_evBoxOk 0 ⟨113, 121, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_26 :
    lm1LoB04a_evBoxOk 0 ⟨121, 137, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_27 :
    lm1LoB04a_evBoxOk 0 ⟨274, 297, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev0_28 :
    lm1LoB04a_evBoxOk 0 ⟨297, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB04a_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB04a_m11 lm1LoB04a_m12 lm1LoB04a_m22
      lm1LoB04a_m11Col lm1LoB04a_m12Col lm1LoB04a_m22Col
      lm1LoB04a_hsI lm1LoB04a_hσI lm1LoB04a_heI
      0 20 1 3 1 lm1LoB04a_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev0_28 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB04a_ev2_0 :
    lm1LoB04a_evBoxOk 2 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_1 :
    lm1LoB04a_evBoxOk 2 ⟨49, 51, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_2 :
    lm1LoB04a_evBoxOk 2 ⟨51, 53, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_3 :
    lm1LoB04a_evBoxOk 2 ⟨53, 55, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_4 :
    lm1LoB04a_evBoxOk 2 ⟨55, 57, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_5 :
    lm1LoB04a_evBoxOk 2 ⟨57, 59, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_6 :
    lm1LoB04a_evBoxOk 2 ⟨59, 63, 16, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_7 :
    lm1LoB04a_evBoxOk 2 ⟨63, 67, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_8 :
    lm1LoB04a_evBoxOk 2 ⟨67, 71, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_9 :
    lm1LoB04a_evBoxOk 2 ⟨71, 73, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_10 :
    lm1LoB04a_evBoxOk 2 ⟨73, 75, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_11 :
    lm1LoB04a_evBoxOk 2 ⟨75, 77, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_12 :
    lm1LoB04a_evBoxOk 2 ⟨77, 79, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_13 :
    lm1LoB04a_evBoxOk 2 ⟨79, 81, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_14 :
    lm1LoB04a_evBoxOk 2 ⟨81, 83, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_15 :
    lm1LoB04a_evBoxOk 2 ⟨83, 85, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_16 :
    lm1LoB04a_evBoxOk 2 ⟨85, 87, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_17 :
    lm1LoB04a_evBoxOk 2 ⟨87, 89, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_18 :
    lm1LoB04a_evBoxOk 2 ⟨89, 91, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_19 :
    lm1LoB04a_evBoxOk 2 ⟨91, 95, 16, 8, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_20 :
    lm1LoB04a_evBoxOk 2 ⟨95, 99, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_21 :
    lm1LoB04a_evBoxOk 2 ⟨99, 103, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_22 :
    lm1LoB04a_evBoxOk 2 ⟨103, 107, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_23 :
    lm1LoB04a_evBoxOk 2 ⟨107, 111, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_24 :
    lm1LoB04a_evBoxOk 2 ⟨111, 119, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_25 :
    lm1LoB04a_evBoxOk 2 ⟨119, 127, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_26 :
    lm1LoB04a_evBoxOk 2 ⟨127, 135, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_27 :
    lm1LoB04a_evBoxOk 2 ⟨135, 143, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_28 :
    lm1LoB04a_evBoxOk 2 ⟨143, 151, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_29 :
    lm1LoB04a_evBoxOk 2 ⟨151, 167, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_30 :
    lm1LoB04a_evBoxOk 2 ⟨167, 183, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_31 :
    lm1LoB04a_evBoxOk 2 ⟨183, 199, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_32 :
    lm1LoB04a_evBoxOk 2 ⟨199, 215, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_33 :
    lm1LoB04a_evBoxOk 2 ⟨215, 231, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_34 :
    lm1LoB04a_evBoxOk 2 ⟨231, 247, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_35 :
    lm1LoB04a_evBoxOk 2 ⟨247, 279, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_36 :
    lm1LoB04a_evBoxOk 2 ⟨558, 599, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev2_37 :
    lm1LoB04a_evBoxOk 2 ⟨599, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB04a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB04a_m11 lm1LoB04a_m12 lm1LoB04a_m22
      lm1LoB04a_m11Col lm1LoB04a_m12Col lm1LoB04a_m22Col
      lm1LoB04a_hsI lm1LoB04a_hσI lm1LoB04a_heI
      2 20 1 3 1 lm1LoB04a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev2_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB04a_ev4_0 :
    lm1LoB04a_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_1 :
    lm1LoB04a_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_2 :
    lm1LoB04a_evBoxOk 4 ⟨22, 23, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_3 :
    lm1LoB04a_evBoxOk 4 ⟨46, 47, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_4 :
    lm1LoB04a_evBoxOk 4 ⟨47, 48, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_5 :
    lm1LoB04a_evBoxOk 4 ⟨48, 49, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_6 :
    lm1LoB04a_evBoxOk 4 ⟨49, 50, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_7 :
    lm1LoB04a_evBoxOk 4 ⟨50, 51, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_8 :
    lm1LoB04a_evBoxOk 4 ⟨51, 53, 8, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_9 :
    lm1LoB04a_evBoxOk 4 ⟨53, 55, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_10 :
    lm1LoB04a_evBoxOk 4 ⟨55, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_11 :
    lm1LoB04a_evBoxOk 4 ⟨57, 59, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_12 :
    lm1LoB04a_evBoxOk 4 ⟨59, 61, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_13 :
    lm1LoB04a_evBoxOk 4 ⟨61, 65, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_14 :
    lm1LoB04a_evBoxOk 4 ⟨65, 69, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_15 :
    lm1LoB04a_evBoxOk 4 ⟨69, 73, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_16 :
    lm1LoB04a_evBoxOk 4 ⟨73, 77, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_17 :
    lm1LoB04a_evBoxOk 4 ⟨77, 81, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_18 :
    lm1LoB04a_evBoxOk 4 ⟨81, 89, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_19 :
    lm1LoB04a_evBoxOk 4 ⟨89, 97, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_20 :
    lm1LoB04a_evBoxOk 4 ⟨97, 105, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_21 :
    lm1LoB04a_evBoxOk 4 ⟨105, 113, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_22 :
    lm1LoB04a_evBoxOk 4 ⟨113, 121, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_23 :
    lm1LoB04a_evBoxOk 4 ⟨121, 129, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_24 :
    lm1LoB04a_evBoxOk 4 ⟨129, 145, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev4_25 :
    lm1LoB04a_evBoxOk 4 ⟨145, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB04a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB04a_m11 lm1LoB04a_m12 lm1LoB04a_m22
      lm1LoB04a_m11Col lm1LoB04a_m12Col lm1LoB04a_m22Col
      lm1LoB04a_hsI lm1LoB04a_hσI lm1LoB04a_heI
      4 20 1 5 1 lm1LoB04a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev4_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB04a_ev6_0 :
    lm1LoB04a_evBoxOk 6 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_1 :
    lm1LoB04a_evBoxOk 6 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_2 :
    lm1LoB04a_evBoxOk 6 ⟨15, 16, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_3 :
    lm1LoB04a_evBoxOk 6 ⟨16, 17, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_4 :
    lm1LoB04a_evBoxOk 6 ⟨17, 18, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_5 :
    lm1LoB04a_evBoxOk 6 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_6 :
    lm1LoB04a_evBoxOk 6 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_7 :
    lm1LoB04a_evBoxOk 6 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_8 :
    lm1LoB04a_evBoxOk 6 ⟨21, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_9 :
    lm1LoB04a_evBoxOk 6 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_10 :
    lm1LoB04a_evBoxOk 6 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_11 :
    lm1LoB04a_evBoxOk 6 ⟨27, 29, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_12 :
    lm1LoB04a_evBoxOk 6 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_13 :
    lm1LoB04a_evBoxOk 6 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_14 :
    lm1LoB04a_evBoxOk 6 ⟨33, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04a_ev6_15 :
    lm1LoB04a_evBoxOk 6 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB04a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB04a_m11 lm1LoB04a_m12 lm1LoB04a_m22
      lm1LoB04a_m11Col lm1LoB04a_m12Col lm1LoB04a_m22Col
      lm1LoB04a_hsI lm1LoB04a_hσI lm1LoB04a_heI
      6 20 1 7 1 lm1LoB04a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04a_ev6_15 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
