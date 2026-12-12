/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09bCore

/-!
# Mixed Even Chunk 5 for `[0.5105,0.512]x[1.155,1.16]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..12]` for `m5a_09b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_09b_ev10_0 :
    m5a_09b_evBoxOk 10 ⟨44, 45, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_1 :
    m5a_09b_evBoxOk 10 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_2 :
    m5a_09b_evBoxOk 10 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_3 :
    m5a_09b_evBoxOk 10 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_4 :
    m5a_09b_evBoxOk 10 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_5 :
    m5a_09b_evBoxOk 10 ⟨49, 50, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_6 :
    m5a_09b_evBoxOk 10 ⟨50, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_7 :
    m5a_09b_evBoxOk 10 ⟨51, 52, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_8 :
    m5a_09b_evBoxOk 10 ⟨104, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_9 :
    m5a_09b_evBoxOk 10 ⟨105, 107, 8, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_10 :
    m5a_09b_evBoxOk 10 ⟨107, 109, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_11 :
    m5a_09b_evBoxOk 10 ⟨109, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_12 :
    m5a_09b_evBoxOk 10 ⟨111, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_13 :
    m5a_09b_evBoxOk 10 ⟨113, 115, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_14 :
    m5a_09b_evBoxOk 10 ⟨115, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_15 :
    m5a_09b_evBoxOk 10 ⟨117, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_16 :
    m5a_09b_evBoxOk 10 ⟨119, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_17 :
    m5a_09b_evBoxOk 10 ⟨121, 123, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_18 :
    m5a_09b_evBoxOk 10 ⟨123, 127, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_19 :
    m5a_09b_evBoxOk 10 ⟨127, 131, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_20 :
    m5a_09b_evBoxOk 10 ⟨131, 135, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_21 :
    m5a_09b_evBoxOk 10 ⟨135, 139, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_22 :
    m5a_09b_evBoxOk 10 ⟨139, 143, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_23 :
    m5a_09b_evBoxOk 10 ⟨143, 147, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_24 :
    m5a_09b_evBoxOk 10 ⟨147, 151, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_25 :
    m5a_09b_evBoxOk 10 ⟨151, 155, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_26 :
    m5a_09b_evBoxOk 10 ⟨155, 159, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_27 :
    m5a_09b_evBoxOk 10 ⟨159, 163, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_28 :
    m5a_09b_evBoxOk 10 ⟨163, 167, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_29 :
    m5a_09b_evBoxOk 10 ⟨167, 171, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_30 :
    m5a_09b_evBoxOk 10 ⟨171, 179, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_31 :
    m5a_09b_evBoxOk 10 ⟨179, 187, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_32 :
    m5a_09b_evBoxOk 10 ⟨187, 195, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_33 :
    m5a_09b_evBoxOk 10 ⟨195, 203, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_34 :
    m5a_09b_evBoxOk 10 ⟨203, 211, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_35 :
    m5a_09b_evBoxOk 10 ⟨211, 219, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_36 :
    m5a_09b_evBoxOk 10 ⟨219, 227, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_37 :
    m5a_09b_evBoxOk 10 ⟨227, 235, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_38 :
    m5a_09b_evBoxOk 10 ⟨235, 243, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_39 :
    m5a_09b_evBoxOk 10 ⟨243, 251, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_40 :
    m5a_09b_evBoxOk 10 ⟨251, 259, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_41 :
    m5a_09b_evBoxOk 10 ⟨259, 267, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_42 :
    m5a_09b_evBoxOk 10 ⟨267, 275, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_43 :
    m5a_09b_evBoxOk 10 ⟨275, 283, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_44 :
    m5a_09b_evBoxOk 10 ⟨283, 291, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_45 :
    m5a_09b_evBoxOk 10 ⟨291, 299, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_46 :
    m5a_09b_evBoxOk 10 ⟨299, 315, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev10_47 :
    m5a_09b_evBoxOk 10 ⟨315, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_09b_ev10_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09b_m11 m5a_09b_m12 m5a_09b_m22
      m5a_09b_m11Col m5a_09b_m12Col m5a_09b_m22Col
      m5a_09b_hsI m5a_09b_hσI m5a_09b_heI
      10 40 1 11 1 m5a_09b_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev10_47 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_09b_ev12_0 :
    m5a_09b_evBoxOk 12 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_1 :
    m5a_09b_evBoxOk 12 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_2 :
    m5a_09b_evBoxOk 12 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_3 :
    m5a_09b_evBoxOk 12 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_4 :
    m5a_09b_evBoxOk 12 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_5 :
    m5a_09b_evBoxOk 12 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_6 :
    m5a_09b_evBoxOk 12 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_7 :
    m5a_09b_evBoxOk 12 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_8 :
    m5a_09b_evBoxOk 12 ⟨60, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_9 :
    m5a_09b_evBoxOk 12 ⟨61, 62, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_10 :
    m5a_09b_evBoxOk 12 ⟨62, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_11 :
    m5a_09b_evBoxOk 12 ⟨63, 64, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_12 :
    m5a_09b_evBoxOk 12 ⟨64, 65, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_13 :
    m5a_09b_evBoxOk 12 ⟨65, 66, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_14 :
    m5a_09b_evBoxOk 12 ⟨66, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_15 :
    m5a_09b_evBoxOk 12 ⟨67, 68, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_16 :
    m5a_09b_evBoxOk 12 ⟨34, 35, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_17 :
    m5a_09b_evBoxOk 12 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_18 :
    m5a_09b_evBoxOk 12 ⟨36, 37, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_19 :
    m5a_09b_evBoxOk 12 ⟨37, 38, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_20 :
    m5a_09b_evBoxOk 12 ⟨38, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_21 :
    m5a_09b_evBoxOk 12 ⟨39, 40, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_22 :
    m5a_09b_evBoxOk 12 ⟨40, 41, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_23 :
    m5a_09b_evBoxOk 12 ⟨41, 42, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_24 :
    m5a_09b_evBoxOk 12 ⟨42, 43, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_25 :
    m5a_09b_evBoxOk 12 ⟨43, 44, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_26 :
    m5a_09b_evBoxOk 12 ⟨22, 23, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_27 :
    m5a_09b_evBoxOk 12 ⟨23, 24, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_28 :
    m5a_09b_evBoxOk 12 ⟨24, 25, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_29 :
    m5a_09b_evBoxOk 12 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_30 :
    m5a_09b_evBoxOk 12 ⟨26, 27, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_31 :
    m5a_09b_evBoxOk 12 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_32 :
    m5a_09b_evBoxOk 12 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_33 :
    m5a_09b_evBoxOk 12 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_34 :
    m5a_09b_evBoxOk 12 ⟨30, 31, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_35 :
    m5a_09b_evBoxOk 12 ⟨31, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_36 :
    m5a_09b_evBoxOk 12 ⟨32, 33, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_37 :
    m5a_09b_evBoxOk 12 ⟨33, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_38 :
    m5a_09b_evBoxOk 12 ⟨34, 35, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_39 :
    m5a_09b_evBoxOk 12 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_40 :
    m5a_09b_evBoxOk 12 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_41 :
    m5a_09b_evBoxOk 12 ⟨37, 39, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_09b_ev12_42 :
    m5a_09b_evBoxOk 12 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_09b_ev12_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09b_m11 m5a_09b_m12 m5a_09b_m22
      m5a_09b_m11Col m5a_09b_m12Col m5a_09b_m22Col
      m5a_09b_hsI m5a_09b_hσI m5a_09b_heI
      12 40 1 13 1 m5a_09b_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09b_ev12_42 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
