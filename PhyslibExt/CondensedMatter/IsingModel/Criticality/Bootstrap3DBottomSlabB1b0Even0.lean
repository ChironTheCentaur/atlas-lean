/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b0Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5170, 0.5184] x [0.7000, 0.7500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..6]` for `botB1b0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1b0_ev0_0 :
    botB1b0_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_1 :
    botB1b0_evBoxOk 0 ⟨25, 27, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_2 :
    botB1b0_evBoxOk 0 ⟨27, 29, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_3 :
    botB1b0_evBoxOk 0 ⟨29, 31, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_4 :
    botB1b0_evBoxOk 0 ⟨31, 33, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_5 :
    botB1b0_evBoxOk 0 ⟨33, 35, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_6 :
    botB1b0_evBoxOk 0 ⟨35, 37, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_7 :
    botB1b0_evBoxOk 0 ⟨37, 39, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_8 :
    botB1b0_evBoxOk 0 ⟨39, 41, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_9 :
    botB1b0_evBoxOk 0 ⟨41, 43, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_10 :
    botB1b0_evBoxOk 0 ⟨43, 45, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_11 :
    botB1b0_evBoxOk 0 ⟨45, 49, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_12 :
    botB1b0_evBoxOk 0 ⟨49, 53, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_13 :
    botB1b0_evBoxOk 0 ⟨53, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_14 :
    botB1b0_evBoxOk 0 ⟨57, 61, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_15 :
    botB1b0_evBoxOk 0 ⟨61, 65, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_16 :
    botB1b0_evBoxOk 0 ⟨65, 69, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_17 :
    botB1b0_evBoxOk 0 ⟨69, 73, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_18 :
    botB1b0_evBoxOk 0 ⟨73, 77, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_19 :
    botB1b0_evBoxOk 0 ⟨77, 81, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_20 :
    botB1b0_evBoxOk 0 ⟨81, 85, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_21 :
    botB1b0_evBoxOk 0 ⟨85, 89, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_22 :
    botB1b0_evBoxOk 0 ⟨89, 97, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_23 :
    botB1b0_evBoxOk 0 ⟨97, 105, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_24 :
    botB1b0_evBoxOk 0 ⟨105, 113, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_25 :
    botB1b0_evBoxOk 0 ⟨113, 121, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_26 :
    botB1b0_evBoxOk 0 ⟨121, 129, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_27 :
    botB1b0_evBoxOk 0 ⟨129, 137, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_28 :
    botB1b0_evBoxOk 0 ⟨137, 145, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_29 :
    botB1b0_evBoxOk 0 ⟨290, 305, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1b0_ev0_30 :
    botB1b0_evBoxOk 0 ⟨305, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB1b0_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col botB1b0_hsI botB1b0_hσI botB1b0_heI
      0 20 1 3 1 botB1b0_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev0_30 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b0_ev2_0 :
    botB1b0_evBoxOk 2 ⟨48, 49, 16, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_1 :
    botB1b0_evBoxOk 2 ⟨49, 51, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_2 :
    botB1b0_evBoxOk 2 ⟨51, 53, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_3 :
    botB1b0_evBoxOk 2 ⟨53, 57, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_4 :
    botB1b0_evBoxOk 2 ⟨57, 61, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_5 :
    botB1b0_evBoxOk 2 ⟨61, 65, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_6 :
    botB1b0_evBoxOk 2 ⟨65, 69, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_7 :
    botB1b0_evBoxOk 2 ⟨69, 73, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_8 :
    botB1b0_evBoxOk 2 ⟨73, 77, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_9 :
    botB1b0_evBoxOk 2 ⟨77, 81, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_10 :
    botB1b0_evBoxOk 2 ⟨81, 85, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_11 :
    botB1b0_evBoxOk 2 ⟨85, 89, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_12 :
    botB1b0_evBoxOk 2 ⟨89, 93, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_13 :
    botB1b0_evBoxOk 2 ⟨93, 97, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_14 :
    botB1b0_evBoxOk 2 ⟨97, 101, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_15 :
    botB1b0_evBoxOk 2 ⟨101, 105, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_16 :
    botB1b0_evBoxOk 2 ⟨105, 113, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_17 :
    botB1b0_evBoxOk 2 ⟨113, 121, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_18 :
    botB1b0_evBoxOk 2 ⟨121, 129, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_19 :
    botB1b0_evBoxOk 2 ⟨129, 137, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_20 :
    botB1b0_evBoxOk 2 ⟨137, 145, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_21 :
    botB1b0_evBoxOk 2 ⟨145, 153, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_22 :
    botB1b0_evBoxOk 2 ⟨153, 161, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_23 :
    botB1b0_evBoxOk 2 ⟨161, 169, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_24 :
    botB1b0_evBoxOk 2 ⟨169, 177, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_25 :
    botB1b0_evBoxOk 2 ⟨177, 193, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_26 :
    botB1b0_evBoxOk 2 ⟨193, 209, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_27 :
    botB1b0_evBoxOk 2 ⟨209, 225, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_28 :
    botB1b0_evBoxOk 2 ⟨225, 241, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_29 :
    botB1b0_evBoxOk 2 ⟨241, 257, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_30 :
    botB1b0_evBoxOk 2 ⟨257, 273, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_31 :
    botB1b0_evBoxOk 2 ⟨273, 289, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_32 :
    botB1b0_evBoxOk 2 ⟨578, 609, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1b0_ev2_33 :
    botB1b0_evBoxOk 2 ⟨609, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB1b0_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col botB1b0_hsI botB1b0_hσI botB1b0_heI
      2 20 1 3 1 botB1b0_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev2_33 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b0_ev4_0 :
    botB1b0_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_1 :
    botB1b0_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_2 :
    botB1b0_evBoxOk 4 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_3 :
    botB1b0_evBoxOk 4 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_4 :
    botB1b0_evBoxOk 4 ⟨24, 25, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_5 :
    botB1b0_evBoxOk 4 ⟨25, 26, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_6 :
    botB1b0_evBoxOk 4 ⟨26, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_7 :
    botB1b0_evBoxOk 4 ⟨27, 28, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_8 :
    botB1b0_evBoxOk 4 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_9 :
    botB1b0_evBoxOk 4 ⟨29, 31, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_10 :
    botB1b0_evBoxOk 4 ⟨31, 33, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_11 :
    botB1b0_evBoxOk 4 ⟨33, 35, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_12 :
    botB1b0_evBoxOk 4 ⟨35, 37, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_13 :
    botB1b0_evBoxOk 4 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_14 :
    botB1b0_evBoxOk 4 ⟨39, 41, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_15 :
    botB1b0_evBoxOk 4 ⟨41, 43, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_16 :
    botB1b0_evBoxOk 4 ⟨43, 45, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_17 :
    botB1b0_evBoxOk 4 ⟨45, 47, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_18 :
    botB1b0_evBoxOk 4 ⟨47, 51, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_19 :
    botB1b0_evBoxOk 4 ⟨51, 55, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_20 :
    botB1b0_evBoxOk 4 ⟨55, 59, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_21 :
    botB1b0_evBoxOk 4 ⟨59, 63, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_22 :
    botB1b0_evBoxOk 4 ⟨63, 67, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_23 :
    botB1b0_evBoxOk 4 ⟨67, 71, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_24 :
    botB1b0_evBoxOk 4 ⟨71, 75, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b0_ev4_25 :
    botB1b0_evBoxOk 4 ⟨75, 80, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB1b0_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col botB1b0_hsI botB1b0_hσI botB1b0_heI
      4 20 1 5 1 botB1b0_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev4_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b0_ev6_0 :
    botB1b0_evBoxOk 6 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_1 :
    botB1b0_evBoxOk 6 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_2 :
    botB1b0_evBoxOk 6 ⟨15, 16, 2, 7, 5, 2⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_3 :
    botB1b0_evBoxOk 6 ⟨16, 17, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_4 :
    botB1b0_evBoxOk 6 ⟨17, 18, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_5 :
    botB1b0_evBoxOk 6 ⟨18, 19, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_6 :
    botB1b0_evBoxOk 6 ⟨19, 20, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_7 :
    botB1b0_evBoxOk 6 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_8 :
    botB1b0_evBoxOk 6 ⟨21, 22, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_9 :
    botB1b0_evBoxOk 6 ⟨22, 23, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_10 :
    botB1b0_evBoxOk 6 ⟨23, 24, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_11 :
    botB1b0_evBoxOk 6 ⟨12, 13, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_12 :
    botB1b0_evBoxOk 6 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_13 :
    botB1b0_evBoxOk 6 ⟨14, 15, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_14 :
    botB1b0_evBoxOk 6 ⟨15, 16, 1, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_15 :
    botB1b0_evBoxOk 6 ⟨16, 17, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_16 :
    botB1b0_evBoxOk 6 ⟨17, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_17 :
    botB1b0_evBoxOk 6 ⟨18, 19, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1b0_ev6_18 :
    botB1b0_evBoxOk 6 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB1b0_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col botB1b0_hsI botB1b0_hσI botB1b0_heI
      6 20 1 7 1 botB1b0_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev6_18 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
