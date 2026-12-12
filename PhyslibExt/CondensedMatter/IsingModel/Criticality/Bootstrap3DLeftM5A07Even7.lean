/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A07Core

/-!
# Mixed Even Chunk 7 for `[0.509,0.5105]x[1.22,1.23]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..26]` for `m5a_07` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_07_ev20_0 :
    m5a_07_evBoxOk 20 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_1 :
    m5a_07_evBoxOk 20 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_2 :
    m5a_07_evBoxOk 20 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_3 :
    m5a_07_evBoxOk 20 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_4 :
    m5a_07_evBoxOk 20 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_5 :
    m5a_07_evBoxOk 20 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_6 :
    m5a_07_evBoxOk 20 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_7 :
    m5a_07_evBoxOk 20 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_8 :
    m5a_07_evBoxOk 20 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_9 :
    m5a_07_evBoxOk 20 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_10 :
    m5a_07_evBoxOk 20 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_11 :
    m5a_07_evBoxOk 20 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_12 :
    m5a_07_evBoxOk 20 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_13 :
    m5a_07_evBoxOk 20 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_14 :
    m5a_07_evBoxOk 20 ⟨28, 29, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_15 :
    m5a_07_evBoxOk 20 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_16 :
    m5a_07_evBoxOk 20 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_17 :
    m5a_07_evBoxOk 20 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_18 :
    m5a_07_evBoxOk 20 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_19 :
    m5a_07_evBoxOk 20 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_20 :
    m5a_07_evBoxOk 20 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_21 :
    m5a_07_evBoxOk 20 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_22 :
    m5a_07_evBoxOk 20 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_23 :
    m5a_07_evBoxOk 20 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_24 :
    m5a_07_evBoxOk 20 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev20_25 :
    m5a_07_evBoxOk 20 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_07_ev20_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_07_m11 m5a_07_m12 m5a_07_m22
      m5a_07_m11Col m5a_07_m12Col m5a_07_m22Col
      m5a_07_hsI m5a_07_hσI m5a_07_heI
      20 40 1 21 1 m5a_07_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev20_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_07_ev22_0 :
    m5a_07_evBoxOk 22 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_1 :
    m5a_07_evBoxOk 22 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_2 :
    m5a_07_evBoxOk 22 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_3 :
    m5a_07_evBoxOk 22 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_4 :
    m5a_07_evBoxOk 22 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_5 :
    m5a_07_evBoxOk 22 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_6 :
    m5a_07_evBoxOk 22 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_7 :
    m5a_07_evBoxOk 22 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_8 :
    m5a_07_evBoxOk 22 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_9 :
    m5a_07_evBoxOk 22 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_10 :
    m5a_07_evBoxOk 22 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_11 :
    m5a_07_evBoxOk 22 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_12 :
    m5a_07_evBoxOk 22 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_13 :
    m5a_07_evBoxOk 22 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_14 :
    m5a_07_evBoxOk 22 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_15 :
    m5a_07_evBoxOk 22 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_16 :
    m5a_07_evBoxOk 22 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_17 :
    m5a_07_evBoxOk 22 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_18 :
    m5a_07_evBoxOk 22 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_19 :
    m5a_07_evBoxOk 22 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_20 :
    m5a_07_evBoxOk 22 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_21 :
    m5a_07_evBoxOk 22 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_22 :
    m5a_07_evBoxOk 22 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev22_23 :
    m5a_07_evBoxOk 22 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_07_ev22_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_07_m11 m5a_07_m12 m5a_07_m22
      m5a_07_m11Col m5a_07_m12Col m5a_07_m22Col
      m5a_07_hsI m5a_07_hσI m5a_07_heI
      22 40 1 23 1 m5a_07_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev22_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_07_ev24_0 :
    m5a_07_evBoxOk 24 ⟨50, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_1 :
    m5a_07_evBoxOk 24 ⟨51, 53, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_2 :
    m5a_07_evBoxOk 24 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_3 :
    m5a_07_evBoxOk 24 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_4 :
    m5a_07_evBoxOk 24 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_5 :
    m5a_07_evBoxOk 24 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_6 :
    m5a_07_evBoxOk 24 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_7 :
    m5a_07_evBoxOk 24 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_8 :
    m5a_07_evBoxOk 24 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_9 :
    m5a_07_evBoxOk 24 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_10 :
    m5a_07_evBoxOk 24 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_11 :
    m5a_07_evBoxOk 24 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_12 :
    m5a_07_evBoxOk 24 ⟨63, 65, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_13 :
    m5a_07_evBoxOk 24 ⟨65, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_14 :
    m5a_07_evBoxOk 24 ⟨67, 69, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_15 :
    m5a_07_evBoxOk 24 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_16 :
    m5a_07_evBoxOk 24 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_17 :
    m5a_07_evBoxOk 24 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_18 :
    m5a_07_evBoxOk 24 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev24_19 :
    m5a_07_evBoxOk 24 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_07_ev24_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_07_m11 m5a_07_m12 m5a_07_m22
      m5a_07_m11Col m5a_07_m12Col m5a_07_m22Col
      m5a_07_hsI m5a_07_hσI m5a_07_heI
      24 40 1 25 1 m5a_07_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev24_19 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_07_ev26_0 :
    m5a_07_evBoxOk 26 ⟨27, 28, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_1 :
    m5a_07_evBoxOk 26 ⟨28, 29, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_2 :
    m5a_07_evBoxOk 26 ⟨29, 30, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_3 :
    m5a_07_evBoxOk 26 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_4 :
    m5a_07_evBoxOk 26 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_5 :
    m5a_07_evBoxOk 26 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_6 :
    m5a_07_evBoxOk 26 ⟨63, 64, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_7 :
    m5a_07_evBoxOk 26 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_8 :
    m5a_07_evBoxOk 26 ⟨65, 66, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_9 :
    m5a_07_evBoxOk 26 ⟨66, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_10 :
    m5a_07_evBoxOk 26 ⟨67, 69, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_11 :
    m5a_07_evBoxOk 26 ⟨69, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_12 :
    m5a_07_evBoxOk 26 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_13 :
    m5a_07_evBoxOk 26 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_14 :
    m5a_07_evBoxOk 26 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_07_ev26_15 :
    m5a_07_evBoxOk 26 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_07_ev26_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_07_m11 m5a_07_m12 m5a_07_m22
      m5a_07_m11Col m5a_07_m12Col m5a_07_m22Col
      m5a_07_hsI m5a_07_hσI m5a_07_heI
      26 40 1 27 1 m5a_07_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_07_ev26_15 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
