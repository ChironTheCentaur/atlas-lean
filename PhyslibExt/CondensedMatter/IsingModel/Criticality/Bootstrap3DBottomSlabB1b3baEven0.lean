/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b3baCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5170, 0.5184] x [0.8750, 0.8875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..4]` for `botB1b3ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1b3ba_ev0_0 :
    botB1b3ba_evBoxOk 0 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_1 :
    botB1b3ba_evBoxOk 0 ⟨49, 51, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_2 :
    botB1b3ba_evBoxOk 0 ⟨51, 53, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_3 :
    botB1b3ba_evBoxOk 0 ⟨53, 57, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_4 :
    botB1b3ba_evBoxOk 0 ⟨57, 61, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_5 :
    botB1b3ba_evBoxOk 0 ⟨61, 65, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_6 :
    botB1b3ba_evBoxOk 0 ⟨65, 69, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_7 :
    botB1b3ba_evBoxOk 0 ⟨69, 73, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_8 :
    botB1b3ba_evBoxOk 0 ⟨73, 77, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_9 :
    botB1b3ba_evBoxOk 0 ⟨77, 81, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_10 :
    botB1b3ba_evBoxOk 0 ⟨81, 85, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_11 :
    botB1b3ba_evBoxOk 0 ⟨85, 89, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_12 :
    botB1b3ba_evBoxOk 0 ⟨89, 93, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_13 :
    botB1b3ba_evBoxOk 0 ⟨93, 97, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_14 :
    botB1b3ba_evBoxOk 0 ⟨97, 105, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_15 :
    botB1b3ba_evBoxOk 0 ⟨105, 113, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_16 :
    botB1b3ba_evBoxOk 0 ⟨113, 121, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_17 :
    botB1b3ba_evBoxOk 0 ⟨121, 129, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_18 :
    botB1b3ba_evBoxOk 0 ⟨129, 137, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_19 :
    botB1b3ba_evBoxOk 0 ⟨137, 145, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_20 :
    botB1b3ba_evBoxOk 0 ⟨145, 153, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_21 :
    botB1b3ba_evBoxOk 0 ⟨153, 161, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_22 :
    botB1b3ba_evBoxOk 0 ⟨161, 169, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_23 :
    botB1b3ba_evBoxOk 0 ⟨169, 177, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_24 :
    botB1b3ba_evBoxOk 0 ⟨177, 193, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_25 :
    botB1b3ba_evBoxOk 0 ⟨193, 209, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_26 :
    botB1b3ba_evBoxOk 0 ⟨209, 225, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_27 :
    botB1b3ba_evBoxOk 0 ⟨225, 241, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_28 :
    botB1b3ba_evBoxOk 0 ⟨241, 257, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_29 :
    botB1b3ba_evBoxOk 0 ⟨257, 273, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_30 :
    botB1b3ba_evBoxOk 0 ⟨273, 289, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_31 :
    botB1b3ba_evBoxOk 0 ⟨578, 609, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev0_32 :
    botB1b3ba_evBoxOk 0 ⟨609, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB1b3ba_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b3ba_m11 botB1b3ba_m12 botB1b3ba_m22
      botB1b3ba_m11Col botB1b3ba_m12Col botB1b3ba_m22Col botB1b3ba_hsI botB1b3ba_hσI botB1b3ba_heI
      0 20 1 3 1 botB1b3ba_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev0_32 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b3ba_ev2_0 :
    botB1b3ba_evBoxOk 2 ⟨96, 97, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_1 :
    botB1b3ba_evBoxOk 2 ⟨97, 99, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_2 :
    botB1b3ba_evBoxOk 2 ⟨99, 103, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_3 :
    botB1b3ba_evBoxOk 2 ⟨103, 107, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_4 :
    botB1b3ba_evBoxOk 2 ⟨107, 111, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_5 :
    botB1b3ba_evBoxOk 2 ⟨111, 115, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_6 :
    botB1b3ba_evBoxOk 2 ⟨115, 123, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_7 :
    botB1b3ba_evBoxOk 2 ⟨123, 131, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_8 :
    botB1b3ba_evBoxOk 2 ⟨131, 139, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_9 :
    botB1b3ba_evBoxOk 2 ⟨139, 147, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_10 :
    botB1b3ba_evBoxOk 2 ⟨147, 151, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_11 :
    botB1b3ba_evBoxOk 2 ⟨151, 155, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_12 :
    botB1b3ba_evBoxOk 2 ⟨155, 159, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_13 :
    botB1b3ba_evBoxOk 2 ⟨159, 163, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_14 :
    botB1b3ba_evBoxOk 2 ⟨163, 167, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_15 :
    botB1b3ba_evBoxOk 2 ⟨167, 171, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_16 :
    botB1b3ba_evBoxOk 2 ⟨171, 175, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_17 :
    botB1b3ba_evBoxOk 2 ⟨175, 179, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_18 :
    botB1b3ba_evBoxOk 2 ⟨179, 183, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_19 :
    botB1b3ba_evBoxOk 2 ⟨183, 191, 32, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_20 :
    botB1b3ba_evBoxOk 2 ⟨191, 199, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_21 :
    botB1b3ba_evBoxOk 2 ⟨199, 207, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_22 :
    botB1b3ba_evBoxOk 2 ⟨207, 215, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_23 :
    botB1b3ba_evBoxOk 2 ⟨215, 223, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_24 :
    botB1b3ba_evBoxOk 2 ⟨223, 239, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_25 :
    botB1b3ba_evBoxOk 2 ⟨239, 255, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_26 :
    botB1b3ba_evBoxOk 2 ⟨255, 271, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_27 :
    botB1b3ba_evBoxOk 2 ⟨271, 287, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_28 :
    botB1b3ba_evBoxOk 2 ⟨287, 303, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_29 :
    botB1b3ba_evBoxOk 2 ⟨303, 319, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_30 :
    botB1b3ba_evBoxOk 2 ⟨319, 335, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_31 :
    botB1b3ba_evBoxOk 2 ⟨335, 351, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_32 :
    botB1b3ba_evBoxOk 2 ⟨351, 367, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_33 :
    botB1b3ba_evBoxOk 2 ⟨367, 399, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_34 :
    botB1b3ba_evBoxOk 2 ⟨399, 431, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_35 :
    botB1b3ba_evBoxOk 2 ⟨431, 463, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_36 :
    botB1b3ba_evBoxOk 2 ⟨463, 495, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_37 :
    botB1b3ba_evBoxOk 2 ⟨495, 527, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_38 :
    botB1b3ba_evBoxOk 2 ⟨527, 559, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_39 :
    botB1b3ba_evBoxOk 2 ⟨559, 591, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev2_40 :
    botB1b3ba_evBoxOk 2 ⟨591, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB1b3ba_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b3ba_m11 botB1b3ba_m12 botB1b3ba_m22
      botB1b3ba_m11Col botB1b3ba_m12Col botB1b3ba_m22Col botB1b3ba_hsI botB1b3ba_hσI botB1b3ba_heI
      2 20 1 3 1 botB1b3ba_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev2_40 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b3ba_ev4_0 :
    botB1b3ba_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_1 :
    botB1b3ba_evBoxOk 4 ⟨21, 22, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_2 :
    botB1b3ba_evBoxOk 4 ⟨22, 23, 4, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_3 :
    botB1b3ba_evBoxOk 4 ⟨46, 47, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_4 :
    botB1b3ba_evBoxOk 4 ⟨47, 48, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_5 :
    botB1b3ba_evBoxOk 4 ⟨48, 49, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_6 :
    botB1b3ba_evBoxOk 4 ⟨49, 50, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_7 :
    botB1b3ba_evBoxOk 4 ⟨50, 51, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_8 :
    botB1b3ba_evBoxOk 4 ⟨51, 52, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_9 :
    botB1b3ba_evBoxOk 4 ⟨52, 53, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_10 :
    botB1b3ba_evBoxOk 4 ⟨53, 55, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_11 :
    botB1b3ba_evBoxOk 4 ⟨55, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_12 :
    botB1b3ba_evBoxOk 4 ⟨57, 59, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_13 :
    botB1b3ba_evBoxOk 4 ⟨59, 61, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_14 :
    botB1b3ba_evBoxOk 4 ⟨61, 63, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_15 :
    botB1b3ba_evBoxOk 4 ⟨63, 67, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_16 :
    botB1b3ba_evBoxOk 4 ⟨67, 71, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_17 :
    botB1b3ba_evBoxOk 4 ⟨71, 75, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_18 :
    botB1b3ba_evBoxOk 4 ⟨75, 79, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_19 :
    botB1b3ba_evBoxOk 4 ⟨79, 83, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_20 :
    botB1b3ba_evBoxOk 4 ⟨83, 87, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_21 :
    botB1b3ba_evBoxOk 4 ⟨87, 91, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_22 :
    botB1b3ba_evBoxOk 4 ⟨91, 95, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_23 :
    botB1b3ba_evBoxOk 4 ⟨95, 103, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_24 :
    botB1b3ba_evBoxOk 4 ⟨103, 111, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_25 :
    botB1b3ba_evBoxOk 4 ⟨111, 119, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_26 :
    botB1b3ba_evBoxOk 4 ⟨119, 127, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_27 :
    botB1b3ba_evBoxOk 4 ⟨127, 135, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_28 :
    botB1b3ba_evBoxOk 4 ⟨135, 143, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_29 :
    botB1b3ba_evBoxOk 4 ⟨143, 151, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b3ba_ev4_30 :
    botB1b3ba_evBoxOk 4 ⟨151, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB1b3ba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b3ba_m11 botB1b3ba_m12 botB1b3ba_m22
      botB1b3ba_m11Col botB1b3ba_m12Col botB1b3ba_m22Col botB1b3ba_hsI botB1b3ba_hσI botB1b3ba_heI
      4 20 1 5 1 botB1b3ba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_ev4_30 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
