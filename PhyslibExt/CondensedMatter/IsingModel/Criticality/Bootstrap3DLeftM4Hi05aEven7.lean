/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aCore

/-!
# Mixed Even Chunk 7 for `[0.507,0.5075]x[1.2625,1.26625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..34]` for `m4hi_05a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_05a_ev20_0 :
    m4hi_05a_evBoxOk 20 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_1 :
    m4hi_05a_evBoxOk 20 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_2 :
    m4hi_05a_evBoxOk 20 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_3 :
    m4hi_05a_evBoxOk 20 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_4 :
    m4hi_05a_evBoxOk 20 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_5 :
    m4hi_05a_evBoxOk 20 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_6 :
    m4hi_05a_evBoxOk 20 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_7 :
    m4hi_05a_evBoxOk 20 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_8 :
    m4hi_05a_evBoxOk 20 ⟨50, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_9 :
    m4hi_05a_evBoxOk 20 ⟨51, 52, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_10 :
    m4hi_05a_evBoxOk 20 ⟨52, 53, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_11 :
    m4hi_05a_evBoxOk 20 ⟨53, 55, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_12 :
    m4hi_05a_evBoxOk 20 ⟨55, 57, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_13 :
    m4hi_05a_evBoxOk 20 ⟨57, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_14 :
    m4hi_05a_evBoxOk 20 ⟨59, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_15 :
    m4hi_05a_evBoxOk 20 ⟨61, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_16 :
    m4hi_05a_evBoxOk 20 ⟨63, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_17 :
    m4hi_05a_evBoxOk 20 ⟨65, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_18 :
    m4hi_05a_evBoxOk 20 ⟨67, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_19 :
    m4hi_05a_evBoxOk 20 ⟨69, 71, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_20 :
    m4hi_05a_evBoxOk 20 ⟨71, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_21 :
    m4hi_05a_evBoxOk 20 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_22 :
    m4hi_05a_evBoxOk 20 ⟨75, 79, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev20_23 :
    m4hi_05a_evBoxOk 20 ⟨79, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_05a_ev20_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      20 40 1 21 1 m4hi_05a_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev20_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_ev22_0 :
    m4hi_05a_evBoxOk 22 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_1 :
    m4hi_05a_evBoxOk 22 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_2 :
    m4hi_05a_evBoxOk 22 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_3 :
    m4hi_05a_evBoxOk 22 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_4 :
    m4hi_05a_evBoxOk 22 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_5 :
    m4hi_05a_evBoxOk 22 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_6 :
    m4hi_05a_evBoxOk 22 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_7 :
    m4hi_05a_evBoxOk 22 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_8 :
    m4hi_05a_evBoxOk 22 ⟨54, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_9 :
    m4hi_05a_evBoxOk 22 ⟨55, 56, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_10 :
    m4hi_05a_evBoxOk 22 ⟨28, 29, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_11 :
    m4hi_05a_evBoxOk 22 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_12 :
    m4hi_05a_evBoxOk 22 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_13 :
    m4hi_05a_evBoxOk 22 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_14 :
    m4hi_05a_evBoxOk 22 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_15 :
    m4hi_05a_evBoxOk 22 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_16 :
    m4hi_05a_evBoxOk 22 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_17 :
    m4hi_05a_evBoxOk 22 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_18 :
    m4hi_05a_evBoxOk 22 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_19 :
    m4hi_05a_evBoxOk 22 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev22_20 :
    m4hi_05a_evBoxOk 22 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_05a_ev22_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      22 40 1 23 1 m4hi_05a_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev22_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_ev24_0 :
    m4hi_05a_evBoxOk 24 ⟨50, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_1 :
    m4hi_05a_evBoxOk 24 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_2 :
    m4hi_05a_evBoxOk 24 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_3 :
    m4hi_05a_evBoxOk 24 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_4 :
    m4hi_05a_evBoxOk 24 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_5 :
    m4hi_05a_evBoxOk 24 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_6 :
    m4hi_05a_evBoxOk 24 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_7 :
    m4hi_05a_evBoxOk 24 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_8 :
    m4hi_05a_evBoxOk 24 ⟨58, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_9 :
    m4hi_05a_evBoxOk 24 ⟨59, 61, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_10 :
    m4hi_05a_evBoxOk 24 ⟨61, 63, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_11 :
    m4hi_05a_evBoxOk 24 ⟨63, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_12 :
    m4hi_05a_evBoxOk 24 ⟨65, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_13 :
    m4hi_05a_evBoxOk 24 ⟨67, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_14 :
    m4hi_05a_evBoxOk 24 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_15 :
    m4hi_05a_evBoxOk 24 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_16 :
    m4hi_05a_evBoxOk 24 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_17 :
    m4hi_05a_evBoxOk 24 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev24_18 :
    m4hi_05a_evBoxOk 24 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_05a_ev24_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      24 40 1 25 1 m4hi_05a_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev24_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_ev26_0 :
    m4hi_05a_evBoxOk 26 ⟨54, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_1 :
    m4hi_05a_evBoxOk 26 ⟨55, 56, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_2 :
    m4hi_05a_evBoxOk 26 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_3 :
    m4hi_05a_evBoxOk 26 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_4 :
    m4hi_05a_evBoxOk 26 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_5 :
    m4hi_05a_evBoxOk 26 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_6 :
    m4hi_05a_evBoxOk 26 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_7 :
    m4hi_05a_evBoxOk 26 ⟨61, 62, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_8 :
    m4hi_05a_evBoxOk 26 ⟨62, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_9 :
    m4hi_05a_evBoxOk 26 ⟨63, 65, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_10 :
    m4hi_05a_evBoxOk 26 ⟨65, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_11 :
    m4hi_05a_evBoxOk 26 ⟨67, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_12 :
    m4hi_05a_evBoxOk 26 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_13 :
    m4hi_05a_evBoxOk 26 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_14 :
    m4hi_05a_evBoxOk 26 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_15 :
    m4hi_05a_evBoxOk 26 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev26_16 :
    m4hi_05a_evBoxOk 26 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_05a_ev26_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      26 40 1 27 1 m4hi_05a_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev26_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_ev28_0 :
    m4hi_05a_evBoxOk 28 ⟨58, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_1 :
    m4hi_05a_evBoxOk 28 ⟨59, 60, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_2 :
    m4hi_05a_evBoxOk 28 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_3 :
    m4hi_05a_evBoxOk 28 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_4 :
    m4hi_05a_evBoxOk 28 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_5 :
    m4hi_05a_evBoxOk 28 ⟨63, 64, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_6 :
    m4hi_05a_evBoxOk 28 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_7 :
    m4hi_05a_evBoxOk 28 ⟨65, 66, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_8 :
    m4hi_05a_evBoxOk 28 ⟨33, 34, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_9 :
    m4hi_05a_evBoxOk 28 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_10 :
    m4hi_05a_evBoxOk 28 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_11 :
    m4hi_05a_evBoxOk 28 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_12 :
    m4hi_05a_evBoxOk 28 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_13 :
    m4hi_05a_evBoxOk 28 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev28_14 :
    m4hi_05a_evBoxOk 28 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_05a_ev28_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      28 40 1 29 1 m4hi_05a_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev28_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_ev30_0 :
    m4hi_05a_evBoxOk 30 ⟨31, 32, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev30_1 :
    m4hi_05a_evBoxOk 30 ⟨32, 33, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev30_2 :
    m4hi_05a_evBoxOk 30 ⟨66, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev30_3 :
    m4hi_05a_evBoxOk 30 ⟨67, 68, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev30_4 :
    m4hi_05a_evBoxOk 30 ⟨68, 69, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev30_5 :
    m4hi_05a_evBoxOk 30 ⟨69, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev30_6 :
    m4hi_05a_evBoxOk 30 ⟨71, 73, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev30_7 :
    m4hi_05a_evBoxOk 30 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev30_8 :
    m4hi_05a_evBoxOk 30 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev30_9 :
    m4hi_05a_evBoxOk 30 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_05a_ev30_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      30 40 1 31 1 m4hi_05a_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev30_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_ev32_0 :
    m4hi_05a_evBoxOk 32 ⟨33, 34, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev32_1 :
    m4hi_05a_evBoxOk 32 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev32_2 :
    m4hi_05a_evBoxOk 32 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev32_3 :
    m4hi_05a_evBoxOk 32 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev32_4 :
    m4hi_05a_evBoxOk 32 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev32_5 :
    m4hi_05a_evBoxOk 32 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev32_6 :
    m4hi_05a_evBoxOk 32 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_05a_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      32 40 1 33 1 m4hi_05a_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev32_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_ev34_0 :
    m4hi_05a_evBoxOk 34 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev34_1 :
    m4hi_05a_evBoxOk 34 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev34_2 :
    m4hi_05a_evBoxOk 34 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev34_3 :
    m4hi_05a_evBoxOk 34 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev34_4 :
    m4hi_05a_evBoxOk 34 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m4hi_05a_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      34 40 1 35 1 m4hi_05a_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
