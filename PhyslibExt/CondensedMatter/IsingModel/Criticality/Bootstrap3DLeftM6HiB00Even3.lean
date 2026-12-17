/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB00Core

/-!
# Mixed Even Continuum Chunk 3 for `[0.5120, 0.5145] x [1.05000, 1.08750]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..16]` for `lm6HiB00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB00_ev8_0 :
    lm6HiB00_evBoxOk 8 ⟨36, 37, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_1 :
    lm6HiB00_evBoxOk 8 ⟨37, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_2 :
    lm6HiB00_evBoxOk 8 ⟨39, 41, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_3 :
    lm6HiB00_evBoxOk 8 ⟨41, 43, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_4 :
    lm6HiB00_evBoxOk 8 ⟨43, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_5 :
    lm6HiB00_evBoxOk 8 ⟨45, 47, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_6 :
    lm6HiB00_evBoxOk 8 ⟨47, 49, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_7 :
    lm6HiB00_evBoxOk 8 ⟨49, 51, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_8 :
    lm6HiB00_evBoxOk 8 ⟨51, 55, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_9 :
    lm6HiB00_evBoxOk 8 ⟨55, 59, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_10 :
    lm6HiB00_evBoxOk 8 ⟨59, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_11 :
    lm6HiB00_evBoxOk 8 ⟨63, 67, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_12 :
    lm6HiB00_evBoxOk 8 ⟨67, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_13 :
    lm6HiB00_evBoxOk 8 ⟨71, 75, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_14 :
    lm6HiB00_evBoxOk 8 ⟨75, 79, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_15 :
    lm6HiB00_evBoxOk 8 ⟨79, 83, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_16 :
    lm6HiB00_evBoxOk 8 ⟨83, 87, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_17 :
    lm6HiB00_evBoxOk 8 ⟨87, 95, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_18 :
    lm6HiB00_evBoxOk 8 ⟨95, 103, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_19 :
    lm6HiB00_evBoxOk 8 ⟨103, 111, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_20 :
    lm6HiB00_evBoxOk 8 ⟨111, 119, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_21 :
    lm6HiB00_evBoxOk 8 ⟨119, 127, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_22 :
    lm6HiB00_evBoxOk 8 ⟨127, 135, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_23 :
    lm6HiB00_evBoxOk 8 ⟨135, 143, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_24 :
    lm6HiB00_evBoxOk 8 ⟨143, 151, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev8_25 :
    lm6HiB00_evBoxOk 8 ⟨151, 160, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB00_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      lm6HiB00_m11Col lm6HiB00_m12Col lm6HiB00_m22Col
      lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      8 40 1 9 1 lm6HiB00_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev8_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB00_ev10_0 :
    lm6HiB00_evBoxOk 10 ⟨22, 23, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_1 :
    lm6HiB00_evBoxOk 10 ⟨23, 24, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_2 :
    lm6HiB00_evBoxOk 10 ⟨24, 25, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_3 :
    lm6HiB00_evBoxOk 10 ⟨25, 27, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_4 :
    lm6HiB00_evBoxOk 10 ⟨27, 29, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_5 :
    lm6HiB00_evBoxOk 10 ⟨29, 31, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_6 :
    lm6HiB00_evBoxOk 10 ⟨31, 33, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_7 :
    lm6HiB00_evBoxOk 10 ⟨33, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_8 :
    lm6HiB00_evBoxOk 10 ⟨35, 37, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_9 :
    lm6HiB00_evBoxOk 10 ⟨37, 39, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_10 :
    lm6HiB00_evBoxOk 10 ⟨39, 41, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_11 :
    lm6HiB00_evBoxOk 10 ⟨41, 43, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_12 :
    lm6HiB00_evBoxOk 10 ⟨43, 45, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_13 :
    lm6HiB00_evBoxOk 10 ⟨45, 49, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_14 :
    lm6HiB00_evBoxOk 10 ⟨49, 53, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_15 :
    lm6HiB00_evBoxOk 10 ⟨53, 57, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_16 :
    lm6HiB00_evBoxOk 10 ⟨57, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_17 :
    lm6HiB00_evBoxOk 10 ⟨61, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_18 :
    lm6HiB00_evBoxOk 10 ⟨65, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_19 :
    lm6HiB00_evBoxOk 10 ⟨69, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev10_20 :
    lm6HiB00_evBoxOk 10 ⟨73, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB00_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      lm6HiB00_m11Col lm6HiB00_m12Col lm6HiB00_m22Col
      lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      10 40 1 11 1 lm6HiB00_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev10_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB00_ev12_0 :
    lm6HiB00_evBoxOk 12 ⟨26, 27, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_1 :
    lm6HiB00_evBoxOk 12 ⟨27, 29, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_2 :
    lm6HiB00_evBoxOk 12 ⟨29, 31, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_3 :
    lm6HiB00_evBoxOk 12 ⟨31, 33, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_4 :
    lm6HiB00_evBoxOk 12 ⟨33, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_5 :
    lm6HiB00_evBoxOk 12 ⟨35, 37, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_6 :
    lm6HiB00_evBoxOk 12 ⟨37, 39, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_7 :
    lm6HiB00_evBoxOk 12 ⟨39, 41, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_8 :
    lm6HiB00_evBoxOk 12 ⟨41, 43, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_9 :
    lm6HiB00_evBoxOk 12 ⟨43, 45, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_10 :
    lm6HiB00_evBoxOk 12 ⟨45, 49, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_11 :
    lm6HiB00_evBoxOk 12 ⟨49, 53, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_12 :
    lm6HiB00_evBoxOk 12 ⟨53, 57, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_13 :
    lm6HiB00_evBoxOk 12 ⟨57, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_14 :
    lm6HiB00_evBoxOk 12 ⟨61, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_15 :
    lm6HiB00_evBoxOk 12 ⟨65, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_16 :
    lm6HiB00_evBoxOk 12 ⟨69, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev12_17 :
    lm6HiB00_evBoxOk 12 ⟨73, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB00_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      lm6HiB00_m11Col lm6HiB00_m12Col lm6HiB00_m22Col
      lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      12 40 1 13 1 lm6HiB00_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev12_17 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB00_ev14_0 :
    lm6HiB00_evBoxOk 14 ⟨15, 16, 1, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_1 :
    lm6HiB00_evBoxOk 14 ⟨16, 17, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_2 :
    lm6HiB00_evBoxOk 14 ⟨17, 18, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_3 :
    lm6HiB00_evBoxOk 14 ⟨18, 19, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_4 :
    lm6HiB00_evBoxOk 14 ⟨19, 20, 1, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_5 :
    lm6HiB00_evBoxOk 14 ⟨20, 21, 1, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_6 :
    lm6HiB00_evBoxOk 14 ⟨21, 23, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_7 :
    lm6HiB00_evBoxOk 14 ⟨23, 25, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_8 :
    lm6HiB00_evBoxOk 14 ⟨25, 27, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_9 :
    lm6HiB00_evBoxOk 14 ⟨27, 29, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_10 :
    lm6HiB00_evBoxOk 14 ⟨29, 31, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_11 :
    lm6HiB00_evBoxOk 14 ⟨31, 33, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_12 :
    lm6HiB00_evBoxOk 14 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_13 :
    lm6HiB00_evBoxOk 14 ⟨35, 37, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev14_14 :
    lm6HiB00_evBoxOk 14 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB00_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      lm6HiB00_m11Col lm6HiB00_m12Col lm6HiB00_m22Col
      lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      14 40 1 15 1 lm6HiB00_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev14_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB00_ev16_0 :
    lm6HiB00_evBoxOk 16 ⟨17, 18, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_1 :
    lm6HiB00_evBoxOk 16 ⟨18, 19, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_2 :
    lm6HiB00_evBoxOk 16 ⟨19, 20, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_3 :
    lm6HiB00_evBoxOk 16 ⟨20, 22, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_4 :
    lm6HiB00_evBoxOk 16 ⟨22, 24, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_5 :
    lm6HiB00_evBoxOk 16 ⟨24, 26, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_6 :
    lm6HiB00_evBoxOk 16 ⟨26, 28, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_7 :
    lm6HiB00_evBoxOk 16 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_8 :
    lm6HiB00_evBoxOk 16 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_9 :
    lm6HiB00_evBoxOk 16 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_10 :
    lm6HiB00_evBoxOk 16 ⟨34, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_11 :
    lm6HiB00_evBoxOk 16 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev16_12 :
    lm6HiB00_evBoxOk 16 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiB00_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      lm6HiB00_m11Col lm6HiB00_m12Col lm6HiB00_m22Col
      lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      16 40 1 17 1 lm6HiB00_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev16_12 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
