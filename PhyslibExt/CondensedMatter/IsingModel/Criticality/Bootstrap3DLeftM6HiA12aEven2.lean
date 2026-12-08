/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12aCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5145, 0.5170] x [1.0000, 1.0250]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..8]` for `lm6HiA12a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12a_ev4_0 :
    lm6HiA12a_evBoxOk 4 ⟨80, 81, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_1 :
    lm6HiA12a_evBoxOk 4 ⟨81, 83, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_2 :
    lm6HiA12a_evBoxOk 4 ⟨83, 85, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_3 :
    lm6HiA12a_evBoxOk 4 ⟨85, 87, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_4 :
    lm6HiA12a_evBoxOk 4 ⟨87, 89, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_5 :
    lm6HiA12a_evBoxOk 4 ⟨89, 91, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_6 :
    lm6HiA12a_evBoxOk 4 ⟨91, 93, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_7 :
    lm6HiA12a_evBoxOk 4 ⟨93, 95, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_8 :
    lm6HiA12a_evBoxOk 4 ⟨95, 97, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_9 :
    lm6HiA12a_evBoxOk 4 ⟨97, 99, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_10 :
    lm6HiA12a_evBoxOk 4 ⟨99, 101, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_11 :
    lm6HiA12a_evBoxOk 4 ⟨101, 103, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_12 :
    lm6HiA12a_evBoxOk 4 ⟨103, 105, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_13 :
    lm6HiA12a_evBoxOk 4 ⟨105, 107, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_14 :
    lm6HiA12a_evBoxOk 4 ⟨107, 109, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_15 :
    lm6HiA12a_evBoxOk 4 ⟨109, 111, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_16 :
    lm6HiA12a_evBoxOk 4 ⟨111, 115, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_17 :
    lm6HiA12a_evBoxOk 4 ⟨115, 119, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_18 :
    lm6HiA12a_evBoxOk 4 ⟨119, 123, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_19 :
    lm6HiA12a_evBoxOk 4 ⟨123, 127, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_20 :
    lm6HiA12a_evBoxOk 4 ⟨127, 131, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_21 :
    lm6HiA12a_evBoxOk 4 ⟨131, 139, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_22 :
    lm6HiA12a_evBoxOk 4 ⟨139, 147, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_23 :
    lm6HiA12a_evBoxOk 4 ⟨147, 155, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_24 :
    lm6HiA12a_evBoxOk 4 ⟨155, 163, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_25 :
    lm6HiA12a_evBoxOk 4 ⟨163, 171, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_26 :
    lm6HiA12a_evBoxOk 4 ⟨171, 179, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_27 :
    lm6HiA12a_evBoxOk 4 ⟨179, 195, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_28 :
    lm6HiA12a_evBoxOk 4 ⟨195, 211, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_29 :
    lm6HiA12a_evBoxOk 4 ⟨211, 227, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_30 :
    lm6HiA12a_evBoxOk 4 ⟨227, 243, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_31 :
    lm6HiA12a_evBoxOk 4 ⟨243, 259, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_32 :
    lm6HiA12a_evBoxOk 4 ⟨259, 275, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_33 :
    lm6HiA12a_evBoxOk 4 ⟨275, 307, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_34 :
    lm6HiA12a_evBoxOk 4 ⟨307, 339, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_35 :
    lm6HiA12a_evBoxOk 4 ⟨339, 371, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_36 :
    lm6HiA12a_evBoxOk 4 ⟨371, 403, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_37 :
    lm6HiA12a_evBoxOk 4 ⟨403, 435, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_38 :
    lm6HiA12a_evBoxOk 4 ⟨435, 467, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_39 :
    lm6HiA12a_evBoxOk 4 ⟨467, 531, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev4_40 :
    lm6HiA12a_evBoxOk 4 ⟨531, 576, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiA12a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_m11 lm6HiA12a_m12 lm6HiA12a_m22
      lm6HiA12a_m11Col lm6HiA12a_m12Col lm6HiA12a_m22Col
      lm6HiA12a_hsI lm6HiA12a_hσI lm6HiA12a_heI
      4 36 1 5 1 lm6HiA12a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev4_40 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_ev6_0 :
    lm6HiA12a_evBoxOk 6 ⟨28, 29, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_1 :
    lm6HiA12a_evBoxOk 6 ⟨29, 30, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_2 :
    lm6HiA12a_evBoxOk 6 ⟨30, 31, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_3 :
    lm6HiA12a_evBoxOk 6 ⟨31, 33, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_4 :
    lm6HiA12a_evBoxOk 6 ⟨33, 35, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_5 :
    lm6HiA12a_evBoxOk 6 ⟨35, 37, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_6 :
    lm6HiA12a_evBoxOk 6 ⟨37, 39, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_7 :
    lm6HiA12a_evBoxOk 6 ⟨39, 41, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_8 :
    lm6HiA12a_evBoxOk 6 ⟨41, 43, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_9 :
    lm6HiA12a_evBoxOk 6 ⟨43, 45, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_10 :
    lm6HiA12a_evBoxOk 6 ⟨45, 49, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_11 :
    lm6HiA12a_evBoxOk 6 ⟨49, 53, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_12 :
    lm6HiA12a_evBoxOk 6 ⟨53, 57, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_13 :
    lm6HiA12a_evBoxOk 6 ⟨57, 61, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_14 :
    lm6HiA12a_evBoxOk 6 ⟨61, 65, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_15 :
    lm6HiA12a_evBoxOk 6 ⟨65, 69, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_16 :
    lm6HiA12a_evBoxOk 6 ⟨69, 77, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_17 :
    lm6HiA12a_evBoxOk 6 ⟨77, 85, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_18 :
    lm6HiA12a_evBoxOk 6 ⟨85, 93, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_19 :
    lm6HiA12a_evBoxOk 6 ⟨93, 101, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_20 :
    lm6HiA12a_evBoxOk 6 ⟨101, 109, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_21 :
    lm6HiA12a_evBoxOk 6 ⟨109, 117, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_22 :
    lm6HiA12a_evBoxOk 6 ⟨117, 133, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev6_23 :
    lm6HiA12a_evBoxOk 6 ⟨133, 144, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiA12a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_m11 lm6HiA12a_m12 lm6HiA12a_m22
      lm6HiA12a_m11Col lm6HiA12a_m12Col lm6HiA12a_m22Col
      lm6HiA12a_hsI lm6HiA12a_hσI lm6HiA12a_heI
      6 36 1 7 1 lm6HiA12a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev6_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_ev8_0 :
    lm6HiA12a_evBoxOk 8 ⟨18, 19, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_1 :
    lm6HiA12a_evBoxOk 8 ⟨19, 20, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_2 :
    lm6HiA12a_evBoxOk 8 ⟨20, 21, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_3 :
    lm6HiA12a_evBoxOk 8 ⟨21, 22, 2, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_4 :
    lm6HiA12a_evBoxOk 8 ⟨11, 12, 1, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_5 :
    lm6HiA12a_evBoxOk 8 ⟨12, 13, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_6 :
    lm6HiA12a_evBoxOk 8 ⟨13, 14, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_7 :
    lm6HiA12a_evBoxOk 8 ⟨14, 15, 1, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_8 :
    lm6HiA12a_evBoxOk 8 ⟨15, 16, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_9 :
    lm6HiA12a_evBoxOk 8 ⟨16, 17, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_10 :
    lm6HiA12a_evBoxOk 8 ⟨17, 18, 1, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_11 :
    lm6HiA12a_evBoxOk 8 ⟨18, 20, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_12 :
    lm6HiA12a_evBoxOk 8 ⟨20, 22, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_13 :
    lm6HiA12a_evBoxOk 8 ⟨22, 24, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_14 :
    lm6HiA12a_evBoxOk 8 ⟨24, 26, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_15 :
    lm6HiA12a_evBoxOk 8 ⟨26, 28, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_16 :
    lm6HiA12a_evBoxOk 8 ⟨28, 30, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_17 :
    lm6HiA12a_evBoxOk 8 ⟨30, 34, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_ev8_18 :
    lm6HiA12a_evBoxOk 8 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiA12a_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_m11 lm6HiA12a_m12 lm6HiA12a_m22
      lm6HiA12a_m11Col lm6HiA12a_m12Col lm6HiA12a_m22Col
      lm6HiA12a_hsI lm6HiA12a_hσI lm6HiA12a_heI
      8 36 1 9 1 lm6HiA12a_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_ev8_18 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
