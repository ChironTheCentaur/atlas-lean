/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03bbCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5120, 0.5145] x [0.8875, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..8]` for `lm6LoB03bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB03bb_ev4_0 :
    lm6LoB03bb_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_1 :
    lm6LoB03bb_evBoxOk 4 ⟨21, 22, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_2 :
    lm6LoB03bb_evBoxOk 4 ⟨44, 45, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_3 :
    lm6LoB03bb_evBoxOk 4 ⟨45, 46, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_4 :
    lm6LoB03bb_evBoxOk 4 ⟨46, 47, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_5 :
    lm6LoB03bb_evBoxOk 4 ⟨47, 48, 8, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_6 :
    lm6LoB03bb_evBoxOk 4 ⟨96, 97, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_7 :
    lm6LoB03bb_evBoxOk 4 ⟨97, 98, 16, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_8 :
    lm6LoB03bb_evBoxOk 4 ⟨196, 197, 32, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_9 :
    lm6LoB03bb_evBoxOk 4 ⟨197, 198, 32, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_10 :
    lm6LoB03bb_evBoxOk 4 ⟨198, 199, 32, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_11 :
    lm6LoB03bb_evBoxOk 4 ⟨199, 201, 32, 7, 5, 2⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_12 :
    lm6LoB03bb_evBoxOk 4 ⟨201, 203, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_13 :
    lm6LoB03bb_evBoxOk 4 ⟨203, 205, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_14 :
    lm6LoB03bb_evBoxOk 4 ⟨205, 209, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_15 :
    lm6LoB03bb_evBoxOk 4 ⟨209, 213, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_16 :
    lm6LoB03bb_evBoxOk 4 ⟨213, 217, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_17 :
    lm6LoB03bb_evBoxOk 4 ⟨217, 225, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_18 :
    lm6LoB03bb_evBoxOk 4 ⟨225, 233, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_19 :
    lm6LoB03bb_evBoxOk 4 ⟨233, 241, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_20 :
    lm6LoB03bb_evBoxOk 4 ⟨241, 249, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_21 :
    lm6LoB03bb_evBoxOk 4 ⟨249, 257, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_22 :
    lm6LoB03bb_evBoxOk 4 ⟨257, 273, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_23 :
    lm6LoB03bb_evBoxOk 4 ⟨273, 289, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_24 :
    lm6LoB03bb_evBoxOk 4 ⟨289, 305, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_25 :
    lm6LoB03bb_evBoxOk 4 ⟨305, 321, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_26 :
    lm6LoB03bb_evBoxOk 4 ⟨321, 337, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_27 :
    lm6LoB03bb_evBoxOk 4 ⟨337, 353, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_28 :
    lm6LoB03bb_evBoxOk 4 ⟨353, 369, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_29 :
    lm6LoB03bb_evBoxOk 4 ⟨369, 385, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_30 :
    lm6LoB03bb_evBoxOk 4 ⟨385, 417, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_31 :
    lm6LoB03bb_evBoxOk 4 ⟨417, 449, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_32 :
    lm6LoB03bb_evBoxOk 4 ⟨449, 481, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_33 :
    lm6LoB03bb_evBoxOk 4 ⟨481, 513, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_34 :
    lm6LoB03bb_evBoxOk 4 ⟨513, 545, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_35 :
    lm6LoB03bb_evBoxOk 4 ⟨545, 577, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_36 :
    lm6LoB03bb_evBoxOk 4 ⟨1154, 1217, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev4_37 :
    lm6LoB03bb_evBoxOk 4 ⟨1217, 1280, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB03bb_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB03bb_m11 lm6LoB03bb_m12 lm6LoB03bb_m22
      lm6LoB03bb_m11Col lm6LoB03bb_m12Col lm6LoB03bb_m22Col
      lm6LoB03bb_hsI lm6LoB03bb_hσI lm6LoB03bb_heI
      4 20 1 5 1 lm6LoB03bb_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev4_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB03bb_ev6_0 :
    lm6LoB03bb_evBoxOk 6 ⟨56, 57, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_1 :
    lm6LoB03bb_evBoxOk 6 ⟨57, 59, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_2 :
    lm6LoB03bb_evBoxOk 6 ⟨59, 61, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_3 :
    lm6LoB03bb_evBoxOk 6 ⟨61, 63, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_4 :
    lm6LoB03bb_evBoxOk 6 ⟨63, 65, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_5 :
    lm6LoB03bb_evBoxOk 6 ⟨65, 69, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_6 :
    lm6LoB03bb_evBoxOk 6 ⟨69, 73, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_7 :
    lm6LoB03bb_evBoxOk 6 ⟨73, 77, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_8 :
    lm6LoB03bb_evBoxOk 6 ⟨77, 81, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_9 :
    lm6LoB03bb_evBoxOk 6 ⟨81, 85, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_10 :
    lm6LoB03bb_evBoxOk 6 ⟨85, 89, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_11 :
    lm6LoB03bb_evBoxOk 6 ⟨89, 93, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_12 :
    lm6LoB03bb_evBoxOk 6 ⟨93, 97, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_13 :
    lm6LoB03bb_evBoxOk 6 ⟨97, 105, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_14 :
    lm6LoB03bb_evBoxOk 6 ⟨105, 113, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_15 :
    lm6LoB03bb_evBoxOk 6 ⟨113, 121, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_16 :
    lm6LoB03bb_evBoxOk 6 ⟨121, 129, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_17 :
    lm6LoB03bb_evBoxOk 6 ⟨129, 137, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_18 :
    lm6LoB03bb_evBoxOk 6 ⟨137, 145, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_19 :
    lm6LoB03bb_evBoxOk 6 ⟨290, 305, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev6_20 :
    lm6LoB03bb_evBoxOk 6 ⟨305, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB03bb_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB03bb_m11 lm6LoB03bb_m12 lm6LoB03bb_m22
      lm6LoB03bb_m11Col lm6LoB03bb_m12Col lm6LoB03bb_m22Col
      lm6LoB03bb_hsI lm6LoB03bb_hσI lm6LoB03bb_heI
      6 20 1 7 1 lm6LoB03bb_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev6_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB03bb_ev8_0 :
    lm6LoB03bb_evBoxOk 8 ⟨36, 37, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_1 :
    lm6LoB03bb_evBoxOk 8 ⟨37, 39, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_2 :
    lm6LoB03bb_evBoxOk 8 ⟨39, 41, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_3 :
    lm6LoB03bb_evBoxOk 8 ⟨41, 43, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_4 :
    lm6LoB03bb_evBoxOk 8 ⟨43, 45, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_5 :
    lm6LoB03bb_evBoxOk 8 ⟨45, 47, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_6 :
    lm6LoB03bb_evBoxOk 8 ⟨47, 49, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_7 :
    lm6LoB03bb_evBoxOk 8 ⟨49, 53, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_8 :
    lm6LoB03bb_evBoxOk 8 ⟨53, 57, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_9 :
    lm6LoB03bb_evBoxOk 8 ⟨57, 61, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_10 :
    lm6LoB03bb_evBoxOk 8 ⟨61, 65, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_11 :
    lm6LoB03bb_evBoxOk 8 ⟨65, 69, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_12 :
    lm6LoB03bb_evBoxOk 8 ⟨69, 73, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_13 :
    lm6LoB03bb_evBoxOk 8 ⟨146, 153, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev8_14 :
    lm6LoB03bb_evBoxOk 8 ⟨153, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB03bb_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB03bb_m11 lm6LoB03bb_m12 lm6LoB03bb_m22
      lm6LoB03bb_m11Col lm6LoB03bb_m12Col lm6LoB03bb_m22Col
      lm6LoB03bb_hsI lm6LoB03bb_hσI lm6LoB03bb_heI
      8 20 1 9 1 lm6LoB03bb_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev8_14 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
