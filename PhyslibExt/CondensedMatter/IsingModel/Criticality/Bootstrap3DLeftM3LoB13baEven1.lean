/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13baCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5090, 0.5120] x [0.8750, 0.8875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..12]` for `lm3LoB13ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB13ba_ev4_0 :
    lm3LoB13ba_evBoxOk 4 ⟨20, 21, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_1 :
    lm3LoB13ba_evBoxOk 4 ⟨21, 22, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_2 :
    lm3LoB13ba_evBoxOk 4 ⟨44, 45, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_3 :
    lm3LoB13ba_evBoxOk 4 ⟨45, 46, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_4 :
    lm3LoB13ba_evBoxOk 4 ⟨46, 47, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_5 :
    lm3LoB13ba_evBoxOk 4 ⟨47, 48, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_6 :
    lm3LoB13ba_evBoxOk 4 ⟨48, 49, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_7 :
    lm3LoB13ba_evBoxOk 4 ⟨49, 50, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_8 :
    lm3LoB13ba_evBoxOk 4 ⟨50, 51, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_9 :
    lm3LoB13ba_evBoxOk 4 ⟨51, 52, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_10 :
    lm3LoB13ba_evBoxOk 4 ⟨52, 53, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_11 :
    lm3LoB13ba_evBoxOk 4 ⟨53, 55, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_12 :
    lm3LoB13ba_evBoxOk 4 ⟨55, 57, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_13 :
    lm3LoB13ba_evBoxOk 4 ⟨57, 59, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_14 :
    lm3LoB13ba_evBoxOk 4 ⟨59, 61, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_15 :
    lm3LoB13ba_evBoxOk 4 ⟨61, 63, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_16 :
    lm3LoB13ba_evBoxOk 4 ⟨63, 67, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_17 :
    lm3LoB13ba_evBoxOk 4 ⟨67, 71, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_18 :
    lm3LoB13ba_evBoxOk 4 ⟨71, 75, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_19 :
    lm3LoB13ba_evBoxOk 4 ⟨75, 79, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_20 :
    lm3LoB13ba_evBoxOk 4 ⟨79, 83, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_21 :
    lm3LoB13ba_evBoxOk 4 ⟨83, 87, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_22 :
    lm3LoB13ba_evBoxOk 4 ⟨87, 91, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_23 :
    lm3LoB13ba_evBoxOk 4 ⟨91, 95, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_24 :
    lm3LoB13ba_evBoxOk 4 ⟨95, 103, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_25 :
    lm3LoB13ba_evBoxOk 4 ⟨103, 111, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_26 :
    lm3LoB13ba_evBoxOk 4 ⟨111, 119, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_27 :
    lm3LoB13ba_evBoxOk 4 ⟨119, 127, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_28 :
    lm3LoB13ba_evBoxOk 4 ⟨127, 135, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_29 :
    lm3LoB13ba_evBoxOk 4 ⟨135, 143, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_30 :
    lm3LoB13ba_evBoxOk 4 ⟨143, 151, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_31 :
    lm3LoB13ba_evBoxOk 4 ⟨151, 159, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_32 :
    lm3LoB13ba_evBoxOk 4 ⟨159, 167, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_33 :
    lm3LoB13ba_evBoxOk 4 ⟨167, 175, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_34 :
    lm3LoB13ba_evBoxOk 4 ⟨175, 191, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev4_35 :
    lm3LoB13ba_evBoxOk 4 ⟨191, 192, 8, 1, 0, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13ba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13ba_m11 lm3LoB13ba_m12 lm3LoB13ba_m22
      lm3LoB13ba_m11Col lm3LoB13ba_m12Col lm3LoB13ba_m22Col
      lm3LoB13ba_hsI lm3LoB13ba_hσI lm3LoB13ba_heI
      4 24 1 5 1 lm3LoB13ba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev4_35 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB13ba_ev6_0 :
    lm3LoB13ba_evBoxOk 6 ⟨56, 57, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_1 :
    lm3LoB13ba_evBoxOk 6 ⟨57, 59, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_2 :
    lm3LoB13ba_evBoxOk 6 ⟨59, 61, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_3 :
    lm3LoB13ba_evBoxOk 6 ⟨61, 63, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_4 :
    lm3LoB13ba_evBoxOk 6 ⟨63, 67, 8, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_5 :
    lm3LoB13ba_evBoxOk 6 ⟨67, 71, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_6 :
    lm3LoB13ba_evBoxOk 6 ⟨71, 75, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_7 :
    lm3LoB13ba_evBoxOk 6 ⟨75, 79, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_8 :
    lm3LoB13ba_evBoxOk 6 ⟨79, 83, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_9 :
    lm3LoB13ba_evBoxOk 6 ⟨83, 87, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_10 :
    lm3LoB13ba_evBoxOk 6 ⟨87, 91, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_11 :
    lm3LoB13ba_evBoxOk 6 ⟨91, 95, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_12 :
    lm3LoB13ba_evBoxOk 6 ⟨95, 99, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_13 :
    lm3LoB13ba_evBoxOk 6 ⟨99, 107, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_14 :
    lm3LoB13ba_evBoxOk 6 ⟨107, 115, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_15 :
    lm3LoB13ba_evBoxOk 6 ⟨115, 123, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_16 :
    lm3LoB13ba_evBoxOk 6 ⟨123, 131, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_17 :
    lm3LoB13ba_evBoxOk 6 ⟨131, 139, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_18 :
    lm3LoB13ba_evBoxOk 6 ⟨139, 147, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_19 :
    lm3LoB13ba_evBoxOk 6 ⟨147, 155, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_20 :
    lm3LoB13ba_evBoxOk 6 ⟨155, 163, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_21 :
    lm3LoB13ba_evBoxOk 6 ⟨163, 171, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_22 :
    lm3LoB13ba_evBoxOk 6 ⟨171, 179, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev6_23 :
    lm3LoB13ba_evBoxOk 6 ⟨179, 192, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13ba_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13ba_m11 lm3LoB13ba_m12 lm3LoB13ba_m22
      lm3LoB13ba_m11Col lm3LoB13ba_m12Col lm3LoB13ba_m22Col
      lm3LoB13ba_hsI lm3LoB13ba_hσI lm3LoB13ba_heI
      6 24 1 7 1 lm3LoB13ba_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev6_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB13ba_ev8_0 :
    lm3LoB13ba_evBoxOk 8 ⟨36, 37, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_1 :
    lm3LoB13ba_evBoxOk 8 ⟨37, 39, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_2 :
    lm3LoB13ba_evBoxOk 8 ⟨39, 41, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_3 :
    lm3LoB13ba_evBoxOk 8 ⟨41, 43, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_4 :
    lm3LoB13ba_evBoxOk 8 ⟨43, 45, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_5 :
    lm3LoB13ba_evBoxOk 8 ⟨45, 47, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_6 :
    lm3LoB13ba_evBoxOk 8 ⟨47, 49, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_7 :
    lm3LoB13ba_evBoxOk 8 ⟨49, 53, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_8 :
    lm3LoB13ba_evBoxOk 8 ⟨53, 57, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_9 :
    lm3LoB13ba_evBoxOk 8 ⟨57, 61, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_10 :
    lm3LoB13ba_evBoxOk 8 ⟨61, 65, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_11 :
    lm3LoB13ba_evBoxOk 8 ⟨65, 69, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_12 :
    lm3LoB13ba_evBoxOk 8 ⟨69, 73, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_13 :
    lm3LoB13ba_evBoxOk 8 ⟨73, 77, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_14 :
    lm3LoB13ba_evBoxOk 8 ⟨77, 81, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_15 :
    lm3LoB13ba_evBoxOk 8 ⟨81, 85, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_16 :
    lm3LoB13ba_evBoxOk 8 ⟨85, 89, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev8_17 :
    lm3LoB13ba_evBoxOk 8 ⟨89, 96, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13ba_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13ba_m11 lm3LoB13ba_m12 lm3LoB13ba_m22
      lm3LoB13ba_m11Col lm3LoB13ba_m12Col lm3LoB13ba_m22Col
      lm3LoB13ba_hsI lm3LoB13ba_hσI lm3LoB13ba_heI
      8 24 1 9 1 lm3LoB13ba_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev8_17 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB13ba_ev10_0 :
    lm3LoB13ba_evBoxOk 10 ⟨22, 23, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_1 :
    lm3LoB13ba_evBoxOk 10 ⟨23, 24, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_2 :
    lm3LoB13ba_evBoxOk 10 ⟨24, 25, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_3 :
    lm3LoB13ba_evBoxOk 10 ⟨25, 27, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_4 :
    lm3LoB13ba_evBoxOk 10 ⟨27, 29, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_5 :
    lm3LoB13ba_evBoxOk 10 ⟨29, 31, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_6 :
    lm3LoB13ba_evBoxOk 10 ⟨31, 33, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_7 :
    lm3LoB13ba_evBoxOk 10 ⟨33, 35, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_8 :
    lm3LoB13ba_evBoxOk 10 ⟨35, 37, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_9 :
    lm3LoB13ba_evBoxOk 10 ⟨37, 39, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_10 :
    lm3LoB13ba_evBoxOk 10 ⟨39, 41, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_11 :
    lm3LoB13ba_evBoxOk 10 ⟨41, 43, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_12 :
    lm3LoB13ba_evBoxOk 10 ⟨43, 45, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev10_13 :
    lm3LoB13ba_evBoxOk 10 ⟨45, 48, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13ba_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13ba_m11 lm3LoB13ba_m12 lm3LoB13ba_m22
      lm3LoB13ba_m11Col lm3LoB13ba_m12Col lm3LoB13ba_m22Col
      lm3LoB13ba_hsI lm3LoB13ba_hσI lm3LoB13ba_heI
      10 24 1 11 1 lm3LoB13ba_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev10_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB13ba_ev12_0 :
    lm3LoB13ba_evBoxOk 12 ⟨26, 27, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_1 :
    lm3LoB13ba_evBoxOk 12 ⟨27, 28, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_2 :
    lm3LoB13ba_evBoxOk 12 ⟨14, 15, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_3 :
    lm3LoB13ba_evBoxOk 12 ⟨15, 16, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_4 :
    lm3LoB13ba_evBoxOk 12 ⟨16, 17, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_5 :
    lm3LoB13ba_evBoxOk 12 ⟨17, 18, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_6 :
    lm3LoB13ba_evBoxOk 12 ⟨18, 19, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_7 :
    lm3LoB13ba_evBoxOk 12 ⟨19, 20, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_8 :
    lm3LoB13ba_evBoxOk 12 ⟨20, 21, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_9 :
    lm3LoB13ba_evBoxOk 12 ⟨21, 22, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_10 :
    lm3LoB13ba_evBoxOk 12 ⟨22, 23, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13ba_ev12_11 :
    lm3LoB13ba_evBoxOk 12 ⟨23, 24, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13ba_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13ba_m11 lm3LoB13ba_m12 lm3LoB13ba_m22
      lm3LoB13ba_m11Col lm3LoB13ba_m12Col lm3LoB13ba_m22Col
      lm3LoB13ba_hsI lm3LoB13ba_hσI lm3LoB13ba_heI
      12 24 1 13 1 lm3LoB13ba_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13ba_ev12_11 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
