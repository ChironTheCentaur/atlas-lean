/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03bbCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5060, 0.5090] x [0.8875, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..8]` for `lm3LoB03bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB03bb_ev4_0 :
    lm3LoB03bb_evBoxOk 4 ⟨20, 21, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_1 :
    lm3LoB03bb_evBoxOk 4 ⟨21, 22, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_2 :
    lm3LoB03bb_evBoxOk 4 ⟨44, 45, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_3 :
    lm3LoB03bb_evBoxOk 4 ⟨45, 46, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_4 :
    lm3LoB03bb_evBoxOk 4 ⟨46, 47, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_5 :
    lm3LoB03bb_evBoxOk 4 ⟨47, 48, 8, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_6 :
    lm3LoB03bb_evBoxOk 4 ⟨96, 97, 16, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_7 :
    lm3LoB03bb_evBoxOk 4 ⟨97, 98, 16, 9, 6, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_8 :
    lm3LoB03bb_evBoxOk 4 ⟨196, 197, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_9 :
    lm3LoB03bb_evBoxOk 4 ⟨197, 198, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_10 :
    lm3LoB03bb_evBoxOk 4 ⟨198, 199, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_11 :
    lm3LoB03bb_evBoxOk 4 ⟨199, 201, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_12 :
    lm3LoB03bb_evBoxOk 4 ⟨201, 203, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_13 :
    lm3LoB03bb_evBoxOk 4 ⟨203, 207, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_14 :
    lm3LoB03bb_evBoxOk 4 ⟨207, 211, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_15 :
    lm3LoB03bb_evBoxOk 4 ⟨211, 215, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_16 :
    lm3LoB03bb_evBoxOk 4 ⟨215, 223, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_17 :
    lm3LoB03bb_evBoxOk 4 ⟨223, 231, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_18 :
    lm3LoB03bb_evBoxOk 4 ⟨231, 239, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_19 :
    lm3LoB03bb_evBoxOk 4 ⟨239, 247, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_20 :
    lm3LoB03bb_evBoxOk 4 ⟨247, 255, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_21 :
    lm3LoB03bb_evBoxOk 4 ⟨255, 271, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_22 :
    lm3LoB03bb_evBoxOk 4 ⟨271, 287, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_23 :
    lm3LoB03bb_evBoxOk 4 ⟨287, 303, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_24 :
    lm3LoB03bb_evBoxOk 4 ⟨303, 319, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_25 :
    lm3LoB03bb_evBoxOk 4 ⟨319, 335, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_26 :
    lm3LoB03bb_evBoxOk 4 ⟨335, 351, 32, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_27 :
    lm3LoB03bb_evBoxOk 4 ⟨351, 367, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_28 :
    lm3LoB03bb_evBoxOk 4 ⟨367, 399, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_29 :
    lm3LoB03bb_evBoxOk 4 ⟨399, 431, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_30 :
    lm3LoB03bb_evBoxOk 4 ⟨431, 463, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_31 :
    lm3LoB03bb_evBoxOk 4 ⟨463, 495, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_32 :
    lm3LoB03bb_evBoxOk 4 ⟨495, 527, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_33 :
    lm3LoB03bb_evBoxOk 4 ⟨527, 559, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_34 :
    lm3LoB03bb_evBoxOk 4 ⟨559, 591, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_35 :
    lm3LoB03bb_evBoxOk 4 ⟨591, 623, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_36 :
    lm3LoB03bb_evBoxOk 4 ⟨623, 655, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_37 :
    lm3LoB03bb_evBoxOk 4 ⟨655, 687, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_38 :
    lm3LoB03bb_evBoxOk 4 ⟨687, 751, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev4_39 :
    lm3LoB03bb_evBoxOk 4 ⟨751, 768, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB03bb_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03bb_m11 lm3LoB03bb_m12 lm3LoB03bb_m22
      lm3LoB03bb_m11Col lm3LoB03bb_m12Col lm3LoB03bb_m22Col
      lm3LoB03bb_hsI lm3LoB03bb_hσI lm3LoB03bb_heI
      4 24 1 5 1 lm3LoB03bb_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev4_39 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB03bb_ev6_0 :
    lm3LoB03bb_evBoxOk 6 ⟨56, 57, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_1 :
    lm3LoB03bb_evBoxOk 6 ⟨57, 59, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_2 :
    lm3LoB03bb_evBoxOk 6 ⟨59, 61, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_3 :
    lm3LoB03bb_evBoxOk 6 ⟨61, 63, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_4 :
    lm3LoB03bb_evBoxOk 6 ⟨63, 65, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_5 :
    lm3LoB03bb_evBoxOk 6 ⟨65, 69, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_6 :
    lm3LoB03bb_evBoxOk 6 ⟨69, 73, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_7 :
    lm3LoB03bb_evBoxOk 6 ⟨73, 77, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_8 :
    lm3LoB03bb_evBoxOk 6 ⟨77, 81, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_9 :
    lm3LoB03bb_evBoxOk 6 ⟨81, 85, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_10 :
    lm3LoB03bb_evBoxOk 6 ⟨85, 89, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_11 :
    lm3LoB03bb_evBoxOk 6 ⟨89, 93, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_12 :
    lm3LoB03bb_evBoxOk 6 ⟨93, 97, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_13 :
    lm3LoB03bb_evBoxOk 6 ⟨97, 105, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_14 :
    lm3LoB03bb_evBoxOk 6 ⟨105, 113, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_15 :
    lm3LoB03bb_evBoxOk 6 ⟨113, 121, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_16 :
    lm3LoB03bb_evBoxOk 6 ⟨121, 129, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_17 :
    lm3LoB03bb_evBoxOk 6 ⟨129, 137, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_18 :
    lm3LoB03bb_evBoxOk 6 ⟨137, 145, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_19 :
    lm3LoB03bb_evBoxOk 6 ⟨145, 153, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_20 :
    lm3LoB03bb_evBoxOk 6 ⟨153, 161, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_21 :
    lm3LoB03bb_evBoxOk 6 ⟨161, 169, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_22 :
    lm3LoB03bb_evBoxOk 6 ⟨169, 177, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev6_23 :
    lm3LoB03bb_evBoxOk 6 ⟨177, 192, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB03bb_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03bb_m11 lm3LoB03bb_m12 lm3LoB03bb_m22
      lm3LoB03bb_m11Col lm3LoB03bb_m12Col lm3LoB03bb_m22Col
      lm3LoB03bb_hsI lm3LoB03bb_hσI lm3LoB03bb_heI
      6 24 1 7 1 lm3LoB03bb_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev6_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB03bb_ev8_0 :
    lm3LoB03bb_evBoxOk 8 ⟨36, 37, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_1 :
    lm3LoB03bb_evBoxOk 8 ⟨37, 39, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_2 :
    lm3LoB03bb_evBoxOk 8 ⟨39, 41, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_3 :
    lm3LoB03bb_evBoxOk 8 ⟨41, 43, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_4 :
    lm3LoB03bb_evBoxOk 8 ⟨43, 45, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_5 :
    lm3LoB03bb_evBoxOk 8 ⟨45, 47, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_6 :
    lm3LoB03bb_evBoxOk 8 ⟨47, 49, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_7 :
    lm3LoB03bb_evBoxOk 8 ⟨49, 51, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_8 :
    lm3LoB03bb_evBoxOk 8 ⟨51, 55, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_9 :
    lm3LoB03bb_evBoxOk 8 ⟨55, 59, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_10 :
    lm3LoB03bb_evBoxOk 8 ⟨59, 63, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_11 :
    lm3LoB03bb_evBoxOk 8 ⟨63, 67, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_12 :
    lm3LoB03bb_evBoxOk 8 ⟨67, 71, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_13 :
    lm3LoB03bb_evBoxOk 8 ⟨71, 75, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_14 :
    lm3LoB03bb_evBoxOk 8 ⟨75, 79, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_15 :
    lm3LoB03bb_evBoxOk 8 ⟨79, 83, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_16 :
    lm3LoB03bb_evBoxOk 8 ⟨83, 87, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_17 :
    lm3LoB03bb_evBoxOk 8 ⟨87, 91, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03bb_ev8_18 :
    lm3LoB03bb_evBoxOk 8 ⟨91, 96, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB03bb_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03bb_m11 lm3LoB03bb_m12 lm3LoB03bb_m22
      lm3LoB03bb_m11Col lm3LoB03bb_m12Col lm3LoB03bb_m22Col
      lm3LoB03bb_hsI lm3LoB03bb_hσI lm3LoB03bb_heI
      8 24 1 9 1 lm3LoB03bb_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03bb_ev8_18 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
