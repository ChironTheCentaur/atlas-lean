/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbaEven2

/-!
# Mixed Even Continuum (Final) for `[0.5090, 0.5105] x [1.142187, 1.150000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..30]` for `lm3HiB11bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11bbba_ev6_0 :
    lm3HiB11bbba_evBoxOk 6 ⟨112, 113, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_1 :
    lm3HiB11bbba_evBoxOk 6 ⟨113, 115, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_2 :
    lm3HiB11bbba_evBoxOk 6 ⟨115, 119, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_3 :
    lm3HiB11bbba_evBoxOk 6 ⟨119, 123, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_4 :
    lm3HiB11bbba_evBoxOk 6 ⟨123, 127, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_5 :
    lm3HiB11bbba_evBoxOk 6 ⟨127, 131, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_6 :
    lm3HiB11bbba_evBoxOk 6 ⟨131, 135, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_7 :
    lm3HiB11bbba_evBoxOk 6 ⟨135, 143, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_8 :
    lm3HiB11bbba_evBoxOk 6 ⟨143, 151, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_9 :
    lm3HiB11bbba_evBoxOk 6 ⟨151, 159, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_10 :
    lm3HiB11bbba_evBoxOk 6 ⟨159, 167, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_11 :
    lm3HiB11bbba_evBoxOk 6 ⟨167, 175, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_12 :
    lm3HiB11bbba_evBoxOk 6 ⟨175, 183, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_13 :
    lm3HiB11bbba_evBoxOk 6 ⟨183, 191, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_14 :
    lm3HiB11bbba_evBoxOk 6 ⟨191, 199, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_15 :
    lm3HiB11bbba_evBoxOk 6 ⟨199, 207, 16, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_16 :
    lm3HiB11bbba_evBoxOk 6 ⟨207, 215, 16, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_17 :
    lm3HiB11bbba_evBoxOk 6 ⟨215, 231, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_18 :
    lm3HiB11bbba_evBoxOk 6 ⟨231, 247, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_19 :
    lm3HiB11bbba_evBoxOk 6 ⟨247, 263, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_20 :
    lm3HiB11bbba_evBoxOk 6 ⟨263, 279, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_21 :
    lm3HiB11bbba_evBoxOk 6 ⟨279, 295, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_22 :
    lm3HiB11bbba_evBoxOk 6 ⟨295, 311, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_23 :
    lm3HiB11bbba_evBoxOk 6 ⟨311, 327, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_24 :
    lm3HiB11bbba_evBoxOk 6 ⟨327, 359, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_25 :
    lm3HiB11bbba_evBoxOk 6 ⟨359, 391, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_26 :
    lm3HiB11bbba_evBoxOk 6 ⟨391, 423, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_27 :
    lm3HiB11bbba_evBoxOk 6 ⟨423, 455, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_28 :
    lm3HiB11bbba_evBoxOk 6 ⟨910, 967, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_29 :
    lm3HiB11bbba_evBoxOk 6 ⟨967, 1024, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      6 32 1 7 1 lm3HiB11bbba_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev6_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev8_0 :
    lm3HiB11bbba_evBoxOk 8 ⟨36, 37, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_1 :
    lm3HiB11bbba_evBoxOk 8 ⟨37, 39, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_2 :
    lm3HiB11bbba_evBoxOk 8 ⟨39, 41, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_3 :
    lm3HiB11bbba_evBoxOk 8 ⟨41, 43, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_4 :
    lm3HiB11bbba_evBoxOk 8 ⟨43, 45, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_5 :
    lm3HiB11bbba_evBoxOk 8 ⟨45, 47, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_6 :
    lm3HiB11bbba_evBoxOk 8 ⟨47, 49, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_7 :
    lm3HiB11bbba_evBoxOk 8 ⟨49, 51, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_8 :
    lm3HiB11bbba_evBoxOk 8 ⟨51, 55, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_9 :
    lm3HiB11bbba_evBoxOk 8 ⟨55, 59, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_10 :
    lm3HiB11bbba_evBoxOk 8 ⟨59, 63, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_11 :
    lm3HiB11bbba_evBoxOk 8 ⟨63, 67, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_12 :
    lm3HiB11bbba_evBoxOk 8 ⟨67, 71, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_13 :
    lm3HiB11bbba_evBoxOk 8 ⟨71, 75, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_14 :
    lm3HiB11bbba_evBoxOk 8 ⟨75, 79, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_15 :
    lm3HiB11bbba_evBoxOk 8 ⟨79, 83, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_16 :
    lm3HiB11bbba_evBoxOk 8 ⟨83, 87, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_17 :
    lm3HiB11bbba_evBoxOk 8 ⟨87, 95, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_18 :
    lm3HiB11bbba_evBoxOk 8 ⟨95, 103, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_19 :
    lm3HiB11bbba_evBoxOk 8 ⟨103, 111, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_20 :
    lm3HiB11bbba_evBoxOk 8 ⟨111, 119, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_21 :
    lm3HiB11bbba_evBoxOk 8 ⟨119, 128, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      8 32 1 9 1 lm3HiB11bbba_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev8_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev10_0 :
    lm3HiB11bbba_evBoxOk 10 ⟨22, 23, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_1 :
    lm3HiB11bbba_evBoxOk 10 ⟨23, 24, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_2 :
    lm3HiB11bbba_evBoxOk 10 ⟨24, 25, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_3 :
    lm3HiB11bbba_evBoxOk 10 ⟨25, 27, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_4 :
    lm3HiB11bbba_evBoxOk 10 ⟨27, 29, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_5 :
    lm3HiB11bbba_evBoxOk 10 ⟨29, 31, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_6 :
    lm3HiB11bbba_evBoxOk 10 ⟨31, 33, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_7 :
    lm3HiB11bbba_evBoxOk 10 ⟨33, 35, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_8 :
    lm3HiB11bbba_evBoxOk 10 ⟨35, 37, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_9 :
    lm3HiB11bbba_evBoxOk 10 ⟨37, 39, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_10 :
    lm3HiB11bbba_evBoxOk 10 ⟨39, 41, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_11 :
    lm3HiB11bbba_evBoxOk 10 ⟨41, 43, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_12 :
    lm3HiB11bbba_evBoxOk 10 ⟨43, 47, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_13 :
    lm3HiB11bbba_evBoxOk 10 ⟨47, 51, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_14 :
    lm3HiB11bbba_evBoxOk 10 ⟨51, 55, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_15 :
    lm3HiB11bbba_evBoxOk 10 ⟨55, 59, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_16 :
    lm3HiB11bbba_evBoxOk 10 ⟨59, 64, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      10 32 1 11 1 lm3HiB11bbba_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev10_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev12_0 :
    lm3HiB11bbba_evBoxOk 12 ⟨26, 27, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_1 :
    lm3HiB11bbba_evBoxOk 12 ⟨27, 29, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_2 :
    lm3HiB11bbba_evBoxOk 12 ⟨29, 31, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_3 :
    lm3HiB11bbba_evBoxOk 12 ⟨31, 33, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_4 :
    lm3HiB11bbba_evBoxOk 12 ⟨33, 35, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_5 :
    lm3HiB11bbba_evBoxOk 12 ⟨35, 37, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_6 :
    lm3HiB11bbba_evBoxOk 12 ⟨37, 39, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_7 :
    lm3HiB11bbba_evBoxOk 12 ⟨39, 41, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_8 :
    lm3HiB11bbba_evBoxOk 12 ⟨41, 43, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_9 :
    lm3HiB11bbba_evBoxOk 12 ⟨43, 47, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_10 :
    lm3HiB11bbba_evBoxOk 12 ⟨47, 51, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_11 :
    lm3HiB11bbba_evBoxOk 12 ⟨51, 55, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_12 :
    lm3HiB11bbba_evBoxOk 12 ⟨55, 59, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_13 :
    lm3HiB11bbba_evBoxOk 12 ⟨59, 64, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      12 32 1 13 1 lm3HiB11bbba_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev12_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev14_0 :
    lm3HiB11bbba_evBoxOk 14 ⟨15, 16, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_1 :
    lm3HiB11bbba_evBoxOk 14 ⟨16, 17, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_2 :
    lm3HiB11bbba_evBoxOk 14 ⟨17, 18, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_3 :
    lm3HiB11bbba_evBoxOk 14 ⟨18, 19, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_4 :
    lm3HiB11bbba_evBoxOk 14 ⟨19, 20, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_5 :
    lm3HiB11bbba_evBoxOk 14 ⟨20, 21, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_6 :
    lm3HiB11bbba_evBoxOk 14 ⟨21, 23, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_7 :
    lm3HiB11bbba_evBoxOk 14 ⟨23, 25, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_8 :
    lm3HiB11bbba_evBoxOk 14 ⟨25, 27, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_9 :
    lm3HiB11bbba_evBoxOk 14 ⟨27, 29, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_10 :
    lm3HiB11bbba_evBoxOk 14 ⟨58, 61, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_11 :
    lm3HiB11bbba_evBoxOk 14 ⟨61, 64, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      14 32 1 15 1 lm3HiB11bbba_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev14_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev16_0 :
    lm3HiB11bbba_evBoxOk 16 ⟨17, 18, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev16_1 :
    lm3HiB11bbba_evBoxOk 16 ⟨18, 19, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev16_2 :
    lm3HiB11bbba_evBoxOk 16 ⟨19, 20, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev16_3 :
    lm3HiB11bbba_evBoxOk 16 ⟨20, 22, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev16_4 :
    lm3HiB11bbba_evBoxOk 16 ⟨22, 24, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev16_5 :
    lm3HiB11bbba_evBoxOk 16 ⟨24, 26, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev16_6 :
    lm3HiB11bbba_evBoxOk 16 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev16_7 :
    lm3HiB11bbba_evBoxOk 16 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev16_8 :
    lm3HiB11bbba_evBoxOk 16 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      16 32 1 17 1 lm3HiB11bbba_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev16_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev18_0 :
    lm3HiB11bbba_evBoxOk 18 ⟨19, 20, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev18_1 :
    lm3HiB11bbba_evBoxOk 18 ⟨20, 21, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev18_2 :
    lm3HiB11bbba_evBoxOk 18 ⟨21, 23, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev18_3 :
    lm3HiB11bbba_evBoxOk 18 ⟨23, 25, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev18_4 :
    lm3HiB11bbba_evBoxOk 18 ⟨25, 27, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev18_5 :
    lm3HiB11bbba_evBoxOk 18 ⟨27, 29, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev18_6 :
    lm3HiB11bbba_evBoxOk 18 ⟨29, 32, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      18 32 1 19 1 lm3HiB11bbba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev18_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev20_0 :
    lm3HiB11bbba_evBoxOk 20 ⟨21, 22, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev20_1 :
    lm3HiB11bbba_evBoxOk 20 ⟨22, 24, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev20_2 :
    lm3HiB11bbba_evBoxOk 20 ⟨24, 26, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev20_3 :
    lm3HiB11bbba_evBoxOk 20 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev20_4 :
    lm3HiB11bbba_evBoxOk 20 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev20_5 :
    lm3HiB11bbba_evBoxOk 20 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      20 32 1 21 1 lm3HiB11bbba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev20_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev22_0 :
    lm3HiB11bbba_evBoxOk 22 ⟨23, 24, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev22_1 :
    lm3HiB11bbba_evBoxOk 22 ⟨24, 26, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev22_2 :
    lm3HiB11bbba_evBoxOk 22 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev22_3 :
    lm3HiB11bbba_evBoxOk 22 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev22_4 :
    lm3HiB11bbba_evBoxOk 22 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      22 32 1 23 1 lm3HiB11bbba_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev22_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev24_0 :
    lm3HiB11bbba_evBoxOk 24 ⟨25, 26, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev24_1 :
    lm3HiB11bbba_evBoxOk 24 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev24_2 :
    lm3HiB11bbba_evBoxOk 24 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev24_3 :
    lm3HiB11bbba_evBoxOk 24 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      24 32 1 25 1 lm3HiB11bbba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev24_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev26_0 :
    lm3HiB11bbba_evBoxOk 26 ⟨27, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev26_1 :
    lm3HiB11bbba_evBoxOk 26 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev26_2 :
    lm3HiB11bbba_evBoxOk 26 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      26 32 1 27 1 lm3HiB11bbba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev26_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev28_0 :
    lm3HiB11bbba_evBoxOk 28 ⟨29, 31, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev28_1 :
    lm3HiB11bbba_evBoxOk 28 ⟨31, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      28 32 1 29 1 lm3HiB11bbba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev28_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbba_ev30_0 :
    lm3HiB11bbba_evBoxOk 30 ⟨31, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      30 32 1 31 1 lm3HiB11bbba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev30_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm3HiB11bbba_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      8144 8168 18275 18400 16000
      32 1 lm3HiB11bbba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm3HiB11bbba_ev0_ok
  | 1 => exact lm3HiB11bbba_ev2_ok
  | 2 => exact lm3HiB11bbba_ev4_ok
  | 3 => exact lm3HiB11bbba_ev6_ok
  | 4 => exact lm3HiB11bbba_ev8_ok
  | 5 => exact lm3HiB11bbba_ev10_ok
  | 6 => exact lm3HiB11bbba_ev12_ok
  | 7 => exact lm3HiB11bbba_ev14_ok
  | 8 => exact lm3HiB11bbba_ev16_ok
  | 9 => exact lm3HiB11bbba_ev18_ok
  | 10 => exact lm3HiB11bbba_ev20_ok
  | 11 => exact lm3HiB11bbba_ev22_ok
  | 12 => exact lm3HiB11bbba_ev24_ok
  | 13 => exact lm3HiB11bbba_ev26_ok
  | 14 => exact lm3HiB11bbba_ev28_ok
  | 15 => exact lm3HiB11bbba_ev30_ok
  | _ + 16 => simp [lm3HiB11bbba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
