/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5060, 0.5090] x [0.99375, 1.0250]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..8]` for `lm3HiA01b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA01b_ev4_0 :
    lm3HiA01b_evBoxOk 4 ⟨40, 41, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_1 :
    lm3HiA01b_evBoxOk 4 ⟨41, 42, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_2 :
    lm3HiA01b_evBoxOk 4 ⟨42, 43, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_3 :
    lm3HiA01b_evBoxOk 4 ⟨43, 44, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_4 :
    lm3HiA01b_evBoxOk 4 ⟨44, 45, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_5 :
    lm3HiA01b_evBoxOk 4 ⟨45, 46, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_6 :
    lm3HiA01b_evBoxOk 4 ⟨46, 47, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_7 :
    lm3HiA01b_evBoxOk 4 ⟨47, 48, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_8 :
    lm3HiA01b_evBoxOk 4 ⟨48, 49, 8, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_9 :
    lm3HiA01b_evBoxOk 4 ⟨49, 50, 8, 15, 5, 2⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_10 :
    lm3HiA01b_evBoxOk 4 ⟨100, 101, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_11 :
    lm3HiA01b_evBoxOk 4 ⟨101, 102, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_12 :
    lm3HiA01b_evBoxOk 4 ⟨102, 103, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_13 :
    lm3HiA01b_evBoxOk 4 ⟨103, 105, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_14 :
    lm3HiA01b_evBoxOk 4 ⟨105, 107, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_15 :
    lm3HiA01b_evBoxOk 4 ⟨107, 109, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_16 :
    lm3HiA01b_evBoxOk 4 ⟨109, 111, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_17 :
    lm3HiA01b_evBoxOk 4 ⟨111, 115, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_18 :
    lm3HiA01b_evBoxOk 4 ⟨115, 119, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_19 :
    lm3HiA01b_evBoxOk 4 ⟨119, 123, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_20 :
    lm3HiA01b_evBoxOk 4 ⟨123, 127, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_21 :
    lm3HiA01b_evBoxOk 4 ⟨127, 135, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_22 :
    lm3HiA01b_evBoxOk 4 ⟨135, 143, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_23 :
    lm3HiA01b_evBoxOk 4 ⟨143, 151, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_24 :
    lm3HiA01b_evBoxOk 4 ⟨151, 159, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_25 :
    lm3HiA01b_evBoxOk 4 ⟨159, 167, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_26 :
    lm3HiA01b_evBoxOk 4 ⟨167, 183, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_27 :
    lm3HiA01b_evBoxOk 4 ⟨183, 199, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_28 :
    lm3HiA01b_evBoxOk 4 ⟨199, 215, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_29 :
    lm3HiA01b_evBoxOk 4 ⟨215, 231, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_30 :
    lm3HiA01b_evBoxOk 4 ⟨231, 247, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_31 :
    lm3HiA01b_evBoxOk 4 ⟨247, 263, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_32 :
    lm3HiA01b_evBoxOk 4 ⟨263, 295, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_33 :
    lm3HiA01b_evBoxOk 4 ⟨295, 327, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_34 :
    lm3HiA01b_evBoxOk 4 ⟨327, 359, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_35 :
    lm3HiA01b_evBoxOk 4 ⟨359, 391, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_36 :
    lm3HiA01b_evBoxOk 4 ⟨391, 423, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_37 :
    lm3HiA01b_evBoxOk 4 ⟨423, 455, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_38 :
    lm3HiA01b_evBoxOk 4 ⟨455, 519, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev4_39 :
    lm3HiA01b_evBoxOk 4 ⟨519, 576, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiA01b_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA01b_m11 lm3HiA01b_m12 lm3HiA01b_m22
      lm3HiA01b_m11Col lm3HiA01b_m12Col lm3HiA01b_m22Col
      lm3HiA01b_hsI lm3HiA01b_hσI lm3HiA01b_heI
      4 36 1 5 1 lm3HiA01b_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev4_39 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiA01b_ev6_0 :
    lm3HiA01b_evBoxOk 6 ⟨28, 29, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_1 :
    lm3HiA01b_evBoxOk 6 ⟨29, 30, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_2 :
    lm3HiA01b_evBoxOk 6 ⟨30, 31, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_3 :
    lm3HiA01b_evBoxOk 6 ⟨31, 33, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_4 :
    lm3HiA01b_evBoxOk 6 ⟨33, 35, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_5 :
    lm3HiA01b_evBoxOk 6 ⟨35, 37, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_6 :
    lm3HiA01b_evBoxOk 6 ⟨37, 39, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_7 :
    lm3HiA01b_evBoxOk 6 ⟨39, 41, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_8 :
    lm3HiA01b_evBoxOk 6 ⟨41, 43, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_9 :
    lm3HiA01b_evBoxOk 6 ⟨43, 47, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_10 :
    lm3HiA01b_evBoxOk 6 ⟨47, 51, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_11 :
    lm3HiA01b_evBoxOk 6 ⟨51, 55, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_12 :
    lm3HiA01b_evBoxOk 6 ⟨55, 59, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_13 :
    lm3HiA01b_evBoxOk 6 ⟨59, 63, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_14 :
    lm3HiA01b_evBoxOk 6 ⟨63, 67, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_15 :
    lm3HiA01b_evBoxOk 6 ⟨67, 75, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_16 :
    lm3HiA01b_evBoxOk 6 ⟨75, 83, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_17 :
    lm3HiA01b_evBoxOk 6 ⟨83, 91, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_18 :
    lm3HiA01b_evBoxOk 6 ⟨91, 99, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_19 :
    lm3HiA01b_evBoxOk 6 ⟨99, 107, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_20 :
    lm3HiA01b_evBoxOk 6 ⟨107, 115, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_21 :
    lm3HiA01b_evBoxOk 6 ⟨115, 131, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev6_22 :
    lm3HiA01b_evBoxOk 6 ⟨131, 144, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiA01b_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA01b_m11 lm3HiA01b_m12 lm3HiA01b_m22
      lm3HiA01b_m11Col lm3HiA01b_m12Col lm3HiA01b_m22Col
      lm3HiA01b_hsI lm3HiA01b_hσI lm3HiA01b_heI
      6 36 1 7 1 lm3HiA01b_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev6_22 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiA01b_ev8_0 :
    lm3HiA01b_evBoxOk 8 ⟨18, 19, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_1 :
    lm3HiA01b_evBoxOk 8 ⟨19, 20, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_2 :
    lm3HiA01b_evBoxOk 8 ⟨20, 21, 2, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_3 :
    lm3HiA01b_evBoxOk 8 ⟨21, 22, 2, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_4 :
    lm3HiA01b_evBoxOk 8 ⟨11, 12, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_5 :
    lm3HiA01b_evBoxOk 8 ⟨12, 13, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_6 :
    lm3HiA01b_evBoxOk 8 ⟨13, 14, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_7 :
    lm3HiA01b_evBoxOk 8 ⟨14, 15, 1, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_8 :
    lm3HiA01b_evBoxOk 8 ⟨15, 16, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_9 :
    lm3HiA01b_evBoxOk 8 ⟨16, 17, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_10 :
    lm3HiA01b_evBoxOk 8 ⟨17, 19, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_11 :
    lm3HiA01b_evBoxOk 8 ⟨19, 21, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_12 :
    lm3HiA01b_evBoxOk 8 ⟨21, 23, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_13 :
    lm3HiA01b_evBoxOk 8 ⟨23, 25, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_14 :
    lm3HiA01b_evBoxOk 8 ⟨25, 27, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_15 :
    lm3HiA01b_evBoxOk 8 ⟨27, 29, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_16 :
    lm3HiA01b_evBoxOk 8 ⟨29, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01b_ev8_17 :
    lm3HiA01b_evBoxOk 8 ⟨33, 36, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiA01b_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA01b_m11 lm3HiA01b_m12 lm3HiA01b_m22
      lm3HiA01b_m11Col lm3HiA01b_m12Col lm3HiA01b_m22Col
      lm3HiA01b_hsI lm3HiA01b_hσI lm3HiA01b_heI
      8 36 1 9 1 lm3HiA01b_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01b_ev8_17 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
