/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b2Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5170, 0.5184] x [0.8000, 0.8500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..4]` for `botB1b2` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1b2_ev0_0 :
    botB1b2_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_1 :
    botB1b2_evBoxOk 0 ⟨25, 26, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_2 :
    botB1b2_evBoxOk 0 ⟨13, 14, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_3 :
    botB1b2_evBoxOk 0 ⟨14, 15, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_4 :
    botB1b2_evBoxOk 0 ⟨15, 16, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_5 :
    botB1b2_evBoxOk 0 ⟨16, 17, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_6 :
    botB1b2_evBoxOk 0 ⟨17, 18, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_7 :
    botB1b2_evBoxOk 0 ⟨18, 19, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_8 :
    botB1b2_evBoxOk 0 ⟨19, 20, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_9 :
    botB1b2_evBoxOk 0 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_10 :
    botB1b2_evBoxOk 0 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_11 :
    botB1b2_evBoxOk 0 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_12 :
    botB1b2_evBoxOk 0 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_13 :
    botB1b2_evBoxOk 0 ⟨12, 13, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_14 :
    botB1b2_evBoxOk 0 ⟨13, 14, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_15 :
    botB1b2_evBoxOk 0 ⟨14, 15, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_16 :
    botB1b2_evBoxOk 0 ⟨15, 16, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_17 :
    botB1b2_evBoxOk 0 ⟨16, 17, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_18 :
    botB1b2_evBoxOk 0 ⟨17, 18, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_19 :
    botB1b2_evBoxOk 0 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_20 :
    botB1b2_evBoxOk 0 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_21 :
    botB1b2_evBoxOk 0 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_22 :
    botB1b2_evBoxOk 0 ⟨21, 22, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_23 :
    botB1b2_evBoxOk 0 ⟨11, 12, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_24 :
    botB1b2_evBoxOk 0 ⟨12, 13, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_25 :
    botB1b2_evBoxOk 0 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_26 :
    botB1b2_evBoxOk 0 ⟨14, 15, 1, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_27 :
    botB1b2_evBoxOk 0 ⟨15, 16, 1, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_28 :
    botB1b2_evBoxOk 0 ⟨16, 17, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_29 :
    botB1b2_evBoxOk 0 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_30 :
    botB1b2_evBoxOk 0 ⟨18, 19, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1b2_ev0_31 :
    botB1b2_evBoxOk 0 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB1b2_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b2_m11 botB1b2_m12 botB1b2_m22
      botB1b2_m11Col botB1b2_m12Col botB1b2_m22Col botB1b2_hsI botB1b2_hσI botB1b2_heI
      0 20 1 3 1 botB1b2_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev0_31 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b2_ev2_0 :
    botB1b2_evBoxOk 2 ⟨96, 97, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_1 :
    botB1b2_evBoxOk 2 ⟨97, 99, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_2 :
    botB1b2_evBoxOk 2 ⟨99, 103, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_3 :
    botB1b2_evBoxOk 2 ⟨103, 107, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_4 :
    botB1b2_evBoxOk 2 ⟨107, 111, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_5 :
    botB1b2_evBoxOk 2 ⟨111, 119, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_6 :
    botB1b2_evBoxOk 2 ⟨119, 127, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_7 :
    botB1b2_evBoxOk 2 ⟨127, 135, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_8 :
    botB1b2_evBoxOk 2 ⟨135, 143, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_9 :
    botB1b2_evBoxOk 2 ⟨143, 151, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_10 :
    botB1b2_evBoxOk 2 ⟨151, 155, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_11 :
    botB1b2_evBoxOk 2 ⟨155, 159, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_12 :
    botB1b2_evBoxOk 2 ⟨159, 163, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_13 :
    botB1b2_evBoxOk 2 ⟨163, 167, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_14 :
    botB1b2_evBoxOk 2 ⟨167, 171, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_15 :
    botB1b2_evBoxOk 2 ⟨171, 175, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_16 :
    botB1b2_evBoxOk 2 ⟨175, 183, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_17 :
    botB1b2_evBoxOk 2 ⟨183, 191, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_18 :
    botB1b2_evBoxOk 2 ⟨191, 199, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_19 :
    botB1b2_evBoxOk 2 ⟨199, 207, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_20 :
    botB1b2_evBoxOk 2 ⟨207, 215, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_21 :
    botB1b2_evBoxOk 2 ⟨215, 223, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_22 :
    botB1b2_evBoxOk 2 ⟨223, 239, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_23 :
    botB1b2_evBoxOk 2 ⟨239, 255, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_24 :
    botB1b2_evBoxOk 2 ⟨255, 271, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_25 :
    botB1b2_evBoxOk 2 ⟨271, 287, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_26 :
    botB1b2_evBoxOk 2 ⟨287, 303, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_27 :
    botB1b2_evBoxOk 2 ⟨303, 319, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_28 :
    botB1b2_evBoxOk 2 ⟨319, 335, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_29 :
    botB1b2_evBoxOk 2 ⟨335, 351, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_30 :
    botB1b2_evBoxOk 2 ⟨351, 367, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_31 :
    botB1b2_evBoxOk 2 ⟨367, 399, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_32 :
    botB1b2_evBoxOk 2 ⟨399, 431, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_33 :
    botB1b2_evBoxOk 2 ⟨431, 463, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_34 :
    botB1b2_evBoxOk 2 ⟨463, 495, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_35 :
    botB1b2_evBoxOk 2 ⟨495, 527, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_36 :
    botB1b2_evBoxOk 2 ⟨527, 559, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_37 :
    botB1b2_evBoxOk 2 ⟨559, 591, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b2_ev2_38 :
    botB1b2_evBoxOk 2 ⟨591, 640, 32, 1, 1, 1⟩ = true := by
  decide +kernel
theorem botB1b2_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b2_m11 botB1b2_m12 botB1b2_m22
      botB1b2_m11Col botB1b2_m12Col botB1b2_m22Col botB1b2_hsI botB1b2_hσI botB1b2_heI
      2 20 1 3 1 botB1b2_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev2_38 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b2_ev4_0 :
    botB1b2_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_1 :
    botB1b2_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_2 :
    botB1b2_evBoxOk 4 ⟨22, 23, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_3 :
    botB1b2_evBoxOk 4 ⟨23, 24, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_4 :
    botB1b2_evBoxOk 4 ⟨24, 25, 4, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_5 :
    botB1b2_evBoxOk 4 ⟨25, 26, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_6 :
    botB1b2_evBoxOk 4 ⟨26, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_7 :
    botB1b2_evBoxOk 4 ⟨27, 28, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_8 :
    botB1b2_evBoxOk 4 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_9 :
    botB1b2_evBoxOk 4 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_10 :
    botB1b2_evBoxOk 4 ⟨30, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_11 :
    botB1b2_evBoxOk 4 ⟨31, 33, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_12 :
    botB1b2_evBoxOk 4 ⟨33, 35, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_13 :
    botB1b2_evBoxOk 4 ⟨35, 37, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_14 :
    botB1b2_evBoxOk 4 ⟨37, 39, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_15 :
    botB1b2_evBoxOk 4 ⟨39, 41, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_16 :
    botB1b2_evBoxOk 4 ⟨41, 43, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_17 :
    botB1b2_evBoxOk 4 ⟨43, 45, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_18 :
    botB1b2_evBoxOk 4 ⟨45, 47, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_19 :
    botB1b2_evBoxOk 4 ⟨47, 51, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_20 :
    botB1b2_evBoxOk 4 ⟨51, 55, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_21 :
    botB1b2_evBoxOk 4 ⟨55, 59, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_22 :
    botB1b2_evBoxOk 4 ⟨59, 63, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_23 :
    botB1b2_evBoxOk 4 ⟨63, 67, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_24 :
    botB1b2_evBoxOk 4 ⟨67, 71, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_25 :
    botB1b2_evBoxOk 4 ⟨71, 75, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1b2_ev4_26 :
    botB1b2_evBoxOk 4 ⟨75, 80, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem botB1b2_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b2_m11 botB1b2_m12 botB1b2_m22
      botB1b2_m11Col botB1b2_m12Col botB1b2_m22Col botB1b2_hsI botB1b2_hσI botB1b2_heI
      4 20 1 5 1 botB1b2_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b2_ev4_26 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
