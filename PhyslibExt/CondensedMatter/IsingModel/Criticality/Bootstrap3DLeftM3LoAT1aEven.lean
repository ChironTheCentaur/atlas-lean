/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1aCore

/-!
# Mixed Even Continuum (Final) for `[0.5090, 0.5120] x [0.6250, 0.6625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..10]` for `lm3LoAT1a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoAT1a_ev0_0 :
    lm3LoAT1a_evBoxOk 0 ⟨24, 25, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_1 :
    lm3LoAT1a_evBoxOk 0 ⟨25, 26, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_2 :
    lm3LoAT1a_evBoxOk 0 ⟨13, 14, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_3 :
    lm3LoAT1a_evBoxOk 0 ⟨14, 15, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_4 :
    lm3LoAT1a_evBoxOk 0 ⟨15, 16, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_5 :
    lm3LoAT1a_evBoxOk 0 ⟨16, 17, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_6 :
    lm3LoAT1a_evBoxOk 0 ⟨17, 18, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_7 :
    lm3LoAT1a_evBoxOk 0 ⟨18, 19, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_8 :
    lm3LoAT1a_evBoxOk 0 ⟨19, 20, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_9 :
    lm3LoAT1a_evBoxOk 0 ⟨20, 21, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_10 :
    lm3LoAT1a_evBoxOk 0 ⟨21, 23, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_11 :
    lm3LoAT1a_evBoxOk 0 ⟨23, 25, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_12 :
    lm3LoAT1a_evBoxOk 0 ⟨25, 27, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_13 :
    lm3LoAT1a_evBoxOk 0 ⟨27, 29, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_14 :
    lm3LoAT1a_evBoxOk 0 ⟨29, 33, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_15 :
    lm3LoAT1a_evBoxOk 0 ⟨33, 37, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_16 :
    lm3LoAT1a_evBoxOk 0 ⟨37, 41, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_17 :
    lm3LoAT1a_evBoxOk 0 ⟨41, 48, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1a_m11 lm3LoAT1a_m12 lm3LoAT1a_m22
      lm3LoAT1a_m11Col lm3LoAT1a_m12Col lm3LoAT1a_m22Col
      lm3LoAT1a_hsI lm3LoAT1a_hσI lm3LoAT1a_heI
      0 12 1 3 1 lm3LoAT1a_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev0_17 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1a_ev2_0 :
    lm3LoAT1a_evBoxOk 2 ⟨96, 97, 32, 6, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_1 :
    lm3LoAT1a_evBoxOk 2 ⟨97, 99, 32, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_2 :
    lm3LoAT1a_evBoxOk 2 ⟨99, 103, 32, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_3 :
    lm3LoAT1a_evBoxOk 2 ⟨103, 107, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_4 :
    lm3LoAT1a_evBoxOk 2 ⟨107, 115, 32, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_5 :
    lm3LoAT1a_evBoxOk 2 ⟨115, 123, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_6 :
    lm3LoAT1a_evBoxOk 2 ⟨123, 131, 32, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_7 :
    lm3LoAT1a_evBoxOk 2 ⟨131, 139, 32, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_8 :
    lm3LoAT1a_evBoxOk 2 ⟨139, 147, 32, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_9 :
    lm3LoAT1a_evBoxOk 2 ⟨147, 155, 32, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_10 :
    lm3LoAT1a_evBoxOk 2 ⟨155, 163, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_11 :
    lm3LoAT1a_evBoxOk 2 ⟨163, 171, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_12 :
    lm3LoAT1a_evBoxOk 2 ⟨171, 179, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_13 :
    lm3LoAT1a_evBoxOk 2 ⟨179, 195, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_14 :
    lm3LoAT1a_evBoxOk 2 ⟨195, 211, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_15 :
    lm3LoAT1a_evBoxOk 2 ⟨211, 227, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_16 :
    lm3LoAT1a_evBoxOk 2 ⟨227, 243, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_17 :
    lm3LoAT1a_evBoxOk 2 ⟨243, 275, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_18 :
    lm3LoAT1a_evBoxOk 2 ⟨275, 307, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_19 :
    lm3LoAT1a_evBoxOk 2 ⟨307, 339, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_20 :
    lm3LoAT1a_evBoxOk 2 ⟨339, 384, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1a_m11 lm3LoAT1a_m12 lm3LoAT1a_m22
      lm3LoAT1a_m11Col lm3LoAT1a_m12Col lm3LoAT1a_m22Col
      lm3LoAT1a_hsI lm3LoAT1a_hσI lm3LoAT1a_heI
      2 12 1 3 1 lm3LoAT1a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev2_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1a_ev4_0 :
    lm3LoAT1a_evBoxOk 4 ⟨80, 81, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_1 :
    lm3LoAT1a_evBoxOk 4 ⟨81, 83, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_2 :
    lm3LoAT1a_evBoxOk 4 ⟨83, 87, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_3 :
    lm3LoAT1a_evBoxOk 4 ⟨87, 91, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_4 :
    lm3LoAT1a_evBoxOk 4 ⟨91, 95, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_5 :
    lm3LoAT1a_evBoxOk 4 ⟨95, 103, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_6 :
    lm3LoAT1a_evBoxOk 4 ⟨103, 111, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_7 :
    lm3LoAT1a_evBoxOk 4 ⟨111, 119, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_8 :
    lm3LoAT1a_evBoxOk 4 ⟨119, 127, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_9 :
    lm3LoAT1a_evBoxOk 4 ⟨127, 143, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_10 :
    lm3LoAT1a_evBoxOk 4 ⟨143, 159, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_11 :
    lm3LoAT1a_evBoxOk 4 ⟨159, 175, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_12 :
    lm3LoAT1a_evBoxOk 4 ⟨175, 192, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1a_m11 lm3LoAT1a_m12 lm3LoAT1a_m22
      lm3LoAT1a_m11Col lm3LoAT1a_m12Col lm3LoAT1a_m22Col
      lm3LoAT1a_hsI lm3LoAT1a_hσI lm3LoAT1a_heI
      4 12 1 5 1 lm3LoAT1a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev4_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1a_ev6_0 :
    lm3LoAT1a_evBoxOk 6 ⟨14, 15, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev6_1 :
    lm3LoAT1a_evBoxOk 6 ⟨15, 16, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev6_2 :
    lm3LoAT1a_evBoxOk 6 ⟨16, 17, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev6_3 :
    lm3LoAT1a_evBoxOk 6 ⟨17, 19, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev6_4 :
    lm3LoAT1a_evBoxOk 6 ⟨19, 21, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev6_5 :
    lm3LoAT1a_evBoxOk 6 ⟨21, 24, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1a_m11 lm3LoAT1a_m12 lm3LoAT1a_m22
      lm3LoAT1a_m11Col lm3LoAT1a_m12Col lm3LoAT1a_m22Col
      lm3LoAT1a_hsI lm3LoAT1a_hσI lm3LoAT1a_heI
      6 12 1 7 1 lm3LoAT1a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev6_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1a_ev8_0 :
    lm3LoAT1a_evBoxOk 8 ⟨18, 19, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev8_1 :
    lm3LoAT1a_evBoxOk 8 ⟨19, 21, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev8_2 :
    lm3LoAT1a_evBoxOk 8 ⟨21, 24, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1a_m11 lm3LoAT1a_m12 lm3LoAT1a_m22
      lm3LoAT1a_m11Col lm3LoAT1a_m12Col lm3LoAT1a_m22Col
      lm3LoAT1a_hsI lm3LoAT1a_hσI lm3LoAT1a_heI
      8 12 1 9 1 lm3LoAT1a_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev8_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1a_ev10_0 :
    lm3LoAT1a_evBoxOk 10 ⟨11, 12, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1a_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1a_m11 lm3LoAT1a_m12 lm3LoAT1a_m22
      lm3LoAT1a_m11Col lm3LoAT1a_m12Col lm3LoAT1a_m22Col
      lm3LoAT1a_hsI lm3LoAT1a_hσI lm3LoAT1a_heI
      10 12 1 11 1 lm3LoAT1a_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1a_ev10_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm3LoAT1a_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm3LoAT1a_m11 lm3LoAT1a_m12 lm3LoAT1a_m22
      lm3LoAT1a_m11Col lm3LoAT1a_m12Col lm3LoAT1a_m22Col
      1018 1024 1250 1325 2000
      12 1 lm3LoAT1a_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm3LoAT1a_ev0_ok
  | 1 => exact lm3LoAT1a_ev2_ok
  | 2 => exact lm3LoAT1a_ev4_ok
  | 3 => exact lm3LoAT1a_ev6_ok
  | 4 => exact lm3LoAT1a_ev8_ok
  | 5 => exact lm3LoAT1a_ev10_ok
  | _ + 6 => simp [lm3LoAT1a_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
