/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB12Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5030, 0.5060] x [0.8000, 0.8500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..8]` for `lm1LoB12` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB12_ev0_0 :
    lm1LoB12_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_1 :
    lm1LoB12_evBoxOk 0 ⟨25, 26, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_2 :
    lm1LoB12_evBoxOk 0 ⟨26, 27, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_3 :
    lm1LoB12_evBoxOk 0 ⟨27, 29, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_4 :
    lm1LoB12_evBoxOk 0 ⟨29, 31, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_5 :
    lm1LoB12_evBoxOk 0 ⟨31, 33, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_6 :
    lm1LoB12_evBoxOk 0 ⟨33, 35, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_7 :
    lm1LoB12_evBoxOk 0 ⟨35, 37, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_8 :
    lm1LoB12_evBoxOk 0 ⟨37, 39, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_9 :
    lm1LoB12_evBoxOk 0 ⟨39, 41, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_10 :
    lm1LoB12_evBoxOk 0 ⟨41, 43, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_11 :
    lm1LoB12_evBoxOk 0 ⟨43, 45, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_12 :
    lm1LoB12_evBoxOk 0 ⟨45, 47, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_13 :
    lm1LoB12_evBoxOk 0 ⟨47, 51, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_14 :
    lm1LoB12_evBoxOk 0 ⟨51, 55, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_15 :
    lm1LoB12_evBoxOk 0 ⟨55, 59, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_16 :
    lm1LoB12_evBoxOk 0 ⟨59, 63, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_17 :
    lm1LoB12_evBoxOk 0 ⟨63, 67, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_18 :
    lm1LoB12_evBoxOk 0 ⟨67, 71, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_19 :
    lm1LoB12_evBoxOk 0 ⟨71, 75, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_20 :
    lm1LoB12_evBoxOk 0 ⟨75, 83, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_21 :
    lm1LoB12_evBoxOk 0 ⟨83, 91, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_22 :
    lm1LoB12_evBoxOk 0 ⟨91, 99, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_23 :
    lm1LoB12_evBoxOk 0 ⟨99, 107, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_24 :
    lm1LoB12_evBoxOk 0 ⟨107, 115, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_25 :
    lm1LoB12_evBoxOk 0 ⟨115, 123, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_26 :
    lm1LoB12_evBoxOk 0 ⟨123, 139, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_27 :
    lm1LoB12_evBoxOk 0 ⟨278, 299, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev0_28 :
    lm1LoB12_evBoxOk 0 ⟨299, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB12_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      lm1LoB12_hsI lm1LoB12_hσI lm1LoB12_heI
      0 20 1 3 1 lm1LoB12_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev0_28 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB12_ev2_0 :
    lm1LoB12_evBoxOk 2 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_1 :
    lm1LoB12_evBoxOk 2 ⟨49, 51, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_2 :
    lm1LoB12_evBoxOk 2 ⟨51, 53, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_3 :
    lm1LoB12_evBoxOk 2 ⟨53, 55, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_4 :
    lm1LoB12_evBoxOk 2 ⟨55, 57, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_5 :
    lm1LoB12_evBoxOk 2 ⟨57, 59, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_6 :
    lm1LoB12_evBoxOk 2 ⟨59, 63, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_7 :
    lm1LoB12_evBoxOk 2 ⟨63, 67, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_8 :
    lm1LoB12_evBoxOk 2 ⟨67, 71, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_9 :
    lm1LoB12_evBoxOk 2 ⟨71, 75, 16, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_10 :
    lm1LoB12_evBoxOk 2 ⟨75, 77, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_11 :
    lm1LoB12_evBoxOk 2 ⟨77, 79, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_12 :
    lm1LoB12_evBoxOk 2 ⟨79, 81, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_13 :
    lm1LoB12_evBoxOk 2 ⟨81, 83, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_14 :
    lm1LoB12_evBoxOk 2 ⟨83, 85, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_15 :
    lm1LoB12_evBoxOk 2 ⟨85, 87, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_16 :
    lm1LoB12_evBoxOk 2 ⟨87, 89, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_17 :
    lm1LoB12_evBoxOk 2 ⟨89, 93, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_18 :
    lm1LoB12_evBoxOk 2 ⟨93, 97, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_19 :
    lm1LoB12_evBoxOk 2 ⟨97, 101, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_20 :
    lm1LoB12_evBoxOk 2 ⟨101, 105, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_21 :
    lm1LoB12_evBoxOk 2 ⟨105, 109, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_22 :
    lm1LoB12_evBoxOk 2 ⟨109, 117, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_23 :
    lm1LoB12_evBoxOk 2 ⟨117, 125, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_24 :
    lm1LoB12_evBoxOk 2 ⟨125, 133, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_25 :
    lm1LoB12_evBoxOk 2 ⟨133, 141, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_26 :
    lm1LoB12_evBoxOk 2 ⟨141, 149, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_27 :
    lm1LoB12_evBoxOk 2 ⟨149, 165, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_28 :
    lm1LoB12_evBoxOk 2 ⟨165, 181, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_29 :
    lm1LoB12_evBoxOk 2 ⟨181, 197, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_30 :
    lm1LoB12_evBoxOk 2 ⟨197, 213, 16, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_31 :
    lm1LoB12_evBoxOk 2 ⟨213, 229, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_32 :
    lm1LoB12_evBoxOk 2 ⟨229, 245, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_33 :
    lm1LoB12_evBoxOk 2 ⟨245, 277, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_34 :
    lm1LoB12_evBoxOk 2 ⟨554, 597, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev2_35 :
    lm1LoB12_evBoxOk 2 ⟨597, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB12_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      lm1LoB12_hsI lm1LoB12_hσI lm1LoB12_heI
      2 20 1 3 1 lm1LoB12_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev2_35 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB12_ev4_0 :
    lm1LoB12_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_1 :
    lm1LoB12_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_2 :
    lm1LoB12_evBoxOk 4 ⟨22, 23, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_3 :
    lm1LoB12_evBoxOk 4 ⟨23, 24, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_4 :
    lm1LoB12_evBoxOk 4 ⟨24, 25, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_5 :
    lm1LoB12_evBoxOk 4 ⟨25, 26, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_6 :
    lm1LoB12_evBoxOk 4 ⟨26, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_7 :
    lm1LoB12_evBoxOk 4 ⟨27, 28, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_8 :
    lm1LoB12_evBoxOk 4 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_9 :
    lm1LoB12_evBoxOk 4 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_10 :
    lm1LoB12_evBoxOk 4 ⟨15, 16, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_11 :
    lm1LoB12_evBoxOk 4 ⟨16, 17, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_12 :
    lm1LoB12_evBoxOk 4 ⟨17, 18, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_13 :
    lm1LoB12_evBoxOk 4 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_14 :
    lm1LoB12_evBoxOk 4 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_15 :
    lm1LoB12_evBoxOk 4 ⟨10, 11, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_16 :
    lm1LoB12_evBoxOk 4 ⟨11, 12, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_17 :
    lm1LoB12_evBoxOk 4 ⟨12, 13, 1, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_18 :
    lm1LoB12_evBoxOk 4 ⟨13, 14, 1, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_19 :
    lm1LoB12_evBoxOk 4 ⟨14, 15, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_20 :
    lm1LoB12_evBoxOk 4 ⟨15, 16, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_21 :
    lm1LoB12_evBoxOk 4 ⟨16, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev4_22 :
    lm1LoB12_evBoxOk 4 ⟨18, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB12_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      lm1LoB12_hsI lm1LoB12_hσI lm1LoB12_heI
      4 20 1 5 1 lm1LoB12_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev4_22 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB12_ev6_0 :
    lm1LoB12_evBoxOk 6 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_1 :
    lm1LoB12_evBoxOk 6 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_2 :
    lm1LoB12_evBoxOk 6 ⟨15, 16, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_3 :
    lm1LoB12_evBoxOk 6 ⟨16, 17, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_4 :
    lm1LoB12_evBoxOk 6 ⟨17, 18, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_5 :
    lm1LoB12_evBoxOk 6 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_6 :
    lm1LoB12_evBoxOk 6 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_7 :
    lm1LoB12_evBoxOk 6 ⟨10, 11, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_8 :
    lm1LoB12_evBoxOk 6 ⟨11, 12, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_9 :
    lm1LoB12_evBoxOk 6 ⟨12, 13, 1, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_10 :
    lm1LoB12_evBoxOk 6 ⟨13, 14, 1, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_11 :
    lm1LoB12_evBoxOk 6 ⟨14, 15, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_12 :
    lm1LoB12_evBoxOk 6 ⟨15, 16, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_13 :
    lm1LoB12_evBoxOk 6 ⟨16, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev6_14 :
    lm1LoB12_evBoxOk 6 ⟨18, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB12_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      lm1LoB12_hsI lm1LoB12_hσI lm1LoB12_heI
      6 20 1 7 1 lm1LoB12_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev6_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB12_ev8_0 :
    lm1LoB12_evBoxOk 8 ⟨18, 19, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev8_1 :
    lm1LoB12_evBoxOk 8 ⟨19, 20, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev8_2 :
    lm1LoB12_evBoxOk 8 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev8_3 :
    lm1LoB12_evBoxOk 8 ⟨21, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev8_4 :
    lm1LoB12_evBoxOk 8 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev8_5 :
    lm1LoB12_evBoxOk 8 ⟨25, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev8_6 :
    lm1LoB12_evBoxOk 8 ⟨27, 29, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev8_7 :
    lm1LoB12_evBoxOk 8 ⟨29, 31, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev8_8 :
    lm1LoB12_evBoxOk 8 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev8_9 :
    lm1LoB12_evBoxOk 8 ⟨33, 37, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev8_10 :
    lm1LoB12_evBoxOk 8 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB12_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      lm1LoB12_hsI lm1LoB12_hσI lm1LoB12_heI
      8 20 1 9 1 lm1LoB12_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev8_10 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
