/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM1bCore

/-!
# Mixed Even Continuum (Final) for `[0.5145, 0.5170] x [0.5875, 0.6250]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..14]` for `lm6LoAM1b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAM1b_ev0_0 :
    lm6LoAM1b_evBoxOk 0 ⟨24, 25, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_1 :
    lm6LoAM1b_evBoxOk 0 ⟨25, 27, 8, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_2 :
    lm6LoAM1b_evBoxOk 0 ⟨27, 29, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_3 :
    lm6LoAM1b_evBoxOk 0 ⟨29, 31, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_4 :
    lm6LoAM1b_evBoxOk 0 ⟨31, 33, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_5 :
    lm6LoAM1b_evBoxOk 0 ⟨33, 35, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_6 :
    lm6LoAM1b_evBoxOk 0 ⟨35, 37, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_7 :
    lm6LoAM1b_evBoxOk 0 ⟨37, 39, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_8 :
    lm6LoAM1b_evBoxOk 0 ⟨39, 41, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_9 :
    lm6LoAM1b_evBoxOk 0 ⟨41, 45, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_10 :
    lm6LoAM1b_evBoxOk 0 ⟨45, 49, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_11 :
    lm6LoAM1b_evBoxOk 0 ⟨49, 53, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_12 :
    lm6LoAM1b_evBoxOk 0 ⟨53, 57, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_13 :
    lm6LoAM1b_evBoxOk 0 ⟨57, 61, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_14 :
    lm6LoAM1b_evBoxOk 0 ⟨61, 69, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_15 :
    lm6LoAM1b_evBoxOk 0 ⟨69, 77, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_16 :
    lm6LoAM1b_evBoxOk 0 ⟨77, 85, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_17 :
    lm6LoAM1b_evBoxOk 0 ⟨85, 93, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_18 :
    lm6LoAM1b_evBoxOk 0 ⟨93, 101, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_19 :
    lm6LoAM1b_evBoxOk 0 ⟨101, 117, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_20 :
    lm6LoAM1b_evBoxOk 0 ⟨117, 128, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1b_m11 lm6LoAM1b_m12 lm6LoAM1b_m22
      lm6LoAM1b_m11Col lm6LoAM1b_m12Col lm6LoAM1b_m22Col
      lm6LoAM1b_hsI lm6LoAM1b_hσI lm6LoAM1b_heI
      0 16 1 3 1 lm6LoAM1b_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev0_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1b_ev2_0 :
    lm6LoAM1b_evBoxOk 2 ⟨96, 97, 32, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_1 :
    lm6LoAM1b_evBoxOk 2 ⟨97, 99, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_2 :
    lm6LoAM1b_evBoxOk 2 ⟨99, 103, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_3 :
    lm6LoAM1b_evBoxOk 2 ⟨103, 107, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_4 :
    lm6LoAM1b_evBoxOk 2 ⟨107, 115, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_5 :
    lm6LoAM1b_evBoxOk 2 ⟨115, 123, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_6 :
    lm6LoAM1b_evBoxOk 2 ⟨123, 131, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_7 :
    lm6LoAM1b_evBoxOk 2 ⟨131, 139, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_8 :
    lm6LoAM1b_evBoxOk 2 ⟨139, 147, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_9 :
    lm6LoAM1b_evBoxOk 2 ⟨147, 155, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_10 :
    lm6LoAM1b_evBoxOk 2 ⟨155, 163, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_11 :
    lm6LoAM1b_evBoxOk 2 ⟨163, 171, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_12 :
    lm6LoAM1b_evBoxOk 2 ⟨171, 187, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_13 :
    lm6LoAM1b_evBoxOk 2 ⟨187, 203, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_14 :
    lm6LoAM1b_evBoxOk 2 ⟨203, 219, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_15 :
    lm6LoAM1b_evBoxOk 2 ⟨219, 235, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_16 :
    lm6LoAM1b_evBoxOk 2 ⟨235, 251, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_17 :
    lm6LoAM1b_evBoxOk 2 ⟨251, 283, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_18 :
    lm6LoAM1b_evBoxOk 2 ⟨283, 315, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_19 :
    lm6LoAM1b_evBoxOk 2 ⟨315, 347, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_20 :
    lm6LoAM1b_evBoxOk 2 ⟨347, 379, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_21 :
    lm6LoAM1b_evBoxOk 2 ⟨379, 411, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_22 :
    lm6LoAM1b_evBoxOk 2 ⟨411, 475, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_23 :
    lm6LoAM1b_evBoxOk 2 ⟨475, 512, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1b_m11 lm6LoAM1b_m12 lm6LoAM1b_m22
      lm6LoAM1b_m11Col lm6LoAM1b_m12Col lm6LoAM1b_m22Col
      lm6LoAM1b_hsI lm6LoAM1b_hσI lm6LoAM1b_heI
      2 16 1 3 1 lm6LoAM1b_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev2_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1b_ev4_0 :
    lm6LoAM1b_evBoxOk 4 ⟨80, 81, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_1 :
    lm6LoAM1b_evBoxOk 4 ⟨81, 83, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_2 :
    lm6LoAM1b_evBoxOk 4 ⟨83, 87, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_3 :
    lm6LoAM1b_evBoxOk 4 ⟨87, 91, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_4 :
    lm6LoAM1b_evBoxOk 4 ⟨91, 95, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_5 :
    lm6LoAM1b_evBoxOk 4 ⟨95, 103, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_6 :
    lm6LoAM1b_evBoxOk 4 ⟨103, 111, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_7 :
    lm6LoAM1b_evBoxOk 4 ⟨111, 119, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_8 :
    lm6LoAM1b_evBoxOk 4 ⟨119, 127, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_9 :
    lm6LoAM1b_evBoxOk 4 ⟨127, 135, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_10 :
    lm6LoAM1b_evBoxOk 4 ⟨135, 151, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_11 :
    lm6LoAM1b_evBoxOk 4 ⟨151, 167, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_12 :
    lm6LoAM1b_evBoxOk 4 ⟨167, 183, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_13 :
    lm6LoAM1b_evBoxOk 4 ⟨183, 199, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_14 :
    lm6LoAM1b_evBoxOk 4 ⟨199, 215, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_15 :
    lm6LoAM1b_evBoxOk 4 ⟨215, 247, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_16 :
    lm6LoAM1b_evBoxOk 4 ⟨247, 256, 16, 1, 0, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1b_m11 lm6LoAM1b_m12 lm6LoAM1b_m22
      lm6LoAM1b_m11Col lm6LoAM1b_m12Col lm6LoAM1b_m22Col
      lm6LoAM1b_hsI lm6LoAM1b_hσI lm6LoAM1b_heI
      4 16 1 5 1 lm6LoAM1b_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev4_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1b_ev6_0 :
    lm6LoAM1b_evBoxOk 6 ⟨14, 15, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev6_1 :
    lm6LoAM1b_evBoxOk 6 ⟨15, 16, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev6_2 :
    lm6LoAM1b_evBoxOk 6 ⟨16, 17, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev6_3 :
    lm6LoAM1b_evBoxOk 6 ⟨17, 18, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev6_4 :
    lm6LoAM1b_evBoxOk 6 ⟨9, 10, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev6_5 :
    lm6LoAM1b_evBoxOk 6 ⟨10, 11, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev6_6 :
    lm6LoAM1b_evBoxOk 6 ⟨11, 12, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev6_7 :
    lm6LoAM1b_evBoxOk 6 ⟨12, 13, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev6_8 :
    lm6LoAM1b_evBoxOk 6 ⟨13, 14, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev6_9 :
    lm6LoAM1b_evBoxOk 6 ⟨14, 16, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1b_m11 lm6LoAM1b_m12 lm6LoAM1b_m22
      lm6LoAM1b_m11Col lm6LoAM1b_m12Col lm6LoAM1b_m22Col
      lm6LoAM1b_hsI lm6LoAM1b_hσI lm6LoAM1b_heI
      6 16 1 7 1 lm6LoAM1b_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev6_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1b_ev8_0 :
    lm6LoAM1b_evBoxOk 8 ⟨18, 19, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev8_1 :
    lm6LoAM1b_evBoxOk 8 ⟨19, 20, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev8_2 :
    lm6LoAM1b_evBoxOk 8 ⟨10, 11, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev8_3 :
    lm6LoAM1b_evBoxOk 8 ⟨11, 12, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev8_4 :
    lm6LoAM1b_evBoxOk 8 ⟨12, 13, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev8_5 :
    lm6LoAM1b_evBoxOk 8 ⟨13, 14, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev8_6 :
    lm6LoAM1b_evBoxOk 8 ⟨14, 16, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1b_m11 lm6LoAM1b_m12 lm6LoAM1b_m22
      lm6LoAM1b_m11Col lm6LoAM1b_m12Col lm6LoAM1b_m22Col
      lm6LoAM1b_hsI lm6LoAM1b_hσI lm6LoAM1b_heI
      8 16 1 9 1 lm6LoAM1b_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev8_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1b_ev10_0 :
    lm6LoAM1b_evBoxOk 10 ⟨22, 23, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev10_1 :
    lm6LoAM1b_evBoxOk 10 ⟨23, 25, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev10_2 :
    lm6LoAM1b_evBoxOk 10 ⟨25, 27, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev10_3 :
    lm6LoAM1b_evBoxOk 10 ⟨27, 29, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev10_4 :
    lm6LoAM1b_evBoxOk 10 ⟨29, 32, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1b_m11 lm6LoAM1b_m12 lm6LoAM1b_m22
      lm6LoAM1b_m11Col lm6LoAM1b_m12Col lm6LoAM1b_m22Col
      lm6LoAM1b_hsI lm6LoAM1b_hσI lm6LoAM1b_heI
      10 16 1 11 1 lm6LoAM1b_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev10_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1b_ev12_0 :
    lm6LoAM1b_evBoxOk 12 ⟨13, 14, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev12_1 :
    lm6LoAM1b_evBoxOk 12 ⟨14, 15, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev12_2 :
    lm6LoAM1b_evBoxOk 12 ⟨15, 16, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1b_m11 lm6LoAM1b_m12 lm6LoAM1b_m22
      lm6LoAM1b_m11Col lm6LoAM1b_m12Col lm6LoAM1b_m22Col
      lm6LoAM1b_hsI lm6LoAM1b_hσI lm6LoAM1b_heI
      12 16 1 13 1 lm6LoAM1b_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev12_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1b_ev14_0 :
    lm6LoAM1b_evBoxOk 14 ⟨15, 16, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAM1b_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1b_m11 lm6LoAM1b_m12 lm6LoAM1b_m22
      lm6LoAM1b_m11Col lm6LoAM1b_m12Col lm6LoAM1b_m22Col
      lm6LoAM1b_hsI lm6LoAM1b_hσI lm6LoAM1b_heI
      14 16 1 15 1 lm6LoAM1b_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1b_ev14_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6LoAM1b_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm6LoAM1b_m11 lm6LoAM1b_m12 lm6LoAM1b_m22
      lm6LoAM1b_m11Col lm6LoAM1b_m12Col lm6LoAM1b_m22Col
      1029 1034 1175 1250 2000
      16 1 lm6LoAM1b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6LoAM1b_ev0_ok
  | 1 => exact lm6LoAM1b_ev2_ok
  | 2 => exact lm6LoAM1b_ev4_ok
  | 3 => exact lm6LoAM1b_ev6_ok
  | 4 => exact lm6LoAM1b_ev8_ok
  | 5 => exact lm6LoAM1b_ev10_ok
  | 6 => exact lm6LoAM1b_ev12_ok
  | 7 => exact lm6LoAM1b_ev14_ok
  | _ + 8 => simp [lm6LoAM1b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
