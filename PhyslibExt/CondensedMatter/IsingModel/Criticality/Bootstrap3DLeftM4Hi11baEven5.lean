/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11baCore

/-!
# Mixed Even Chunk 5 for `[0.5085,0.509]x[1.26625,1.268125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..12]` for `m4hi_11ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11ba_ev10_0 :
    m4hi_11ba_evBoxOk 10 ⟨44, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_1 :
    m4hi_11ba_evBoxOk 10 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_2 :
    m4hi_11ba_evBoxOk 10 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_3 :
    m4hi_11ba_evBoxOk 10 ⟨47, 48, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_4 :
    m4hi_11ba_evBoxOk 10 ⟨96, 97, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_5 :
    m4hi_11ba_evBoxOk 10 ⟨97, 98, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_6 :
    m4hi_11ba_evBoxOk 10 ⟨98, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_7 :
    m4hi_11ba_evBoxOk 10 ⟨99, 100, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_8 :
    m4hi_11ba_evBoxOk 10 ⟨100, 101, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_9 :
    m4hi_11ba_evBoxOk 10 ⟨101, 102, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_10 :
    m4hi_11ba_evBoxOk 10 ⟨102, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_11 :
    m4hi_11ba_evBoxOk 10 ⟨103, 104, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_12 :
    m4hi_11ba_evBoxOk 10 ⟨104, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_13 :
    m4hi_11ba_evBoxOk 10 ⟨105, 106, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_14 :
    m4hi_11ba_evBoxOk 10 ⟨53, 54, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_15 :
    m4hi_11ba_evBoxOk 10 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_16 :
    m4hi_11ba_evBoxOk 10 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_17 :
    m4hi_11ba_evBoxOk 10 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_18 :
    m4hi_11ba_evBoxOk 10 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_19 :
    m4hi_11ba_evBoxOk 10 ⟨58, 59, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_20 :
    m4hi_11ba_evBoxOk 10 ⟨59, 60, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_21 :
    m4hi_11ba_evBoxOk 10 ⟨30, 31, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_22 :
    m4hi_11ba_evBoxOk 10 ⟨31, 32, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_23 :
    m4hi_11ba_evBoxOk 10 ⟨32, 33, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_24 :
    m4hi_11ba_evBoxOk 10 ⟨33, 34, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_25 :
    m4hi_11ba_evBoxOk 10 ⟨34, 35, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_26 :
    m4hi_11ba_evBoxOk 10 ⟨35, 36, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_27 :
    m4hi_11ba_evBoxOk 10 ⟨36, 37, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_28 :
    m4hi_11ba_evBoxOk 10 ⟨37, 38, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_29 :
    m4hi_11ba_evBoxOk 10 ⟨38, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_30 :
    m4hi_11ba_evBoxOk 10 ⟨39, 40, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_31 :
    m4hi_11ba_evBoxOk 10 ⟨40, 41, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_32 :
    m4hi_11ba_evBoxOk 10 ⟨41, 42, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_33 :
    m4hi_11ba_evBoxOk 10 ⟨21, 22, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_34 :
    m4hi_11ba_evBoxOk 10 ⟨22, 23, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_35 :
    m4hi_11ba_evBoxOk 10 ⟨23, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_36 :
    m4hi_11ba_evBoxOk 10 ⟨24, 25, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_37 :
    m4hi_11ba_evBoxOk 10 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_38 :
    m4hi_11ba_evBoxOk 10 ⟨26, 27, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_39 :
    m4hi_11ba_evBoxOk 10 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_40 :
    m4hi_11ba_evBoxOk 10 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_41 :
    m4hi_11ba_evBoxOk 10 ⟨29, 30, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_42 :
    m4hi_11ba_evBoxOk 10 ⟨30, 31, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_43 :
    m4hi_11ba_evBoxOk 10 ⟨31, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_44 :
    m4hi_11ba_evBoxOk 10 ⟨32, 33, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_45 :
    m4hi_11ba_evBoxOk 10 ⟨33, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_46 :
    m4hi_11ba_evBoxOk 10 ⟨34, 35, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_47 :
    m4hi_11ba_evBoxOk 10 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_48 :
    m4hi_11ba_evBoxOk 10 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_49 :
    m4hi_11ba_evBoxOk 10 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev10_50 :
    m4hi_11ba_evBoxOk 10 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_11ba_ev10_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      10 40 1 11 1 m4hi_11ba_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev10_50 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4hi_11ba_ev12_0 :
    m4hi_11ba_evBoxOk 12 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_1 :
    m4hi_11ba_evBoxOk 12 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_2 :
    m4hi_11ba_evBoxOk 12 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_3 :
    m4hi_11ba_evBoxOk 12 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_4 :
    m4hi_11ba_evBoxOk 12 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_5 :
    m4hi_11ba_evBoxOk 12 ⟨57, 58, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_6 :
    m4hi_11ba_evBoxOk 12 ⟨116, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_7 :
    m4hi_11ba_evBoxOk 12 ⟨117, 118, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_8 :
    m4hi_11ba_evBoxOk 12 ⟨118, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_9 :
    m4hi_11ba_evBoxOk 12 ⟨119, 121, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_10 :
    m4hi_11ba_evBoxOk 12 ⟨121, 123, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_11 :
    m4hi_11ba_evBoxOk 12 ⟨123, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_12 :
    m4hi_11ba_evBoxOk 12 ⟨125, 127, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_13 :
    m4hi_11ba_evBoxOk 12 ⟨127, 129, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_14 :
    m4hi_11ba_evBoxOk 12 ⟨129, 131, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_15 :
    m4hi_11ba_evBoxOk 12 ⟨131, 133, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_16 :
    m4hi_11ba_evBoxOk 12 ⟨133, 137, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_17 :
    m4hi_11ba_evBoxOk 12 ⟨137, 141, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_18 :
    m4hi_11ba_evBoxOk 12 ⟨141, 145, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_19 :
    m4hi_11ba_evBoxOk 12 ⟨145, 149, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_20 :
    m4hi_11ba_evBoxOk 12 ⟨149, 153, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_21 :
    m4hi_11ba_evBoxOk 12 ⟨153, 157, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_22 :
    m4hi_11ba_evBoxOk 12 ⟨157, 161, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_23 :
    m4hi_11ba_evBoxOk 12 ⟨161, 165, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_24 :
    m4hi_11ba_evBoxOk 12 ⟨165, 169, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_25 :
    m4hi_11ba_evBoxOk 12 ⟨169, 173, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_26 :
    m4hi_11ba_evBoxOk 12 ⟨173, 181, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_27 :
    m4hi_11ba_evBoxOk 12 ⟨181, 189, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_28 :
    m4hi_11ba_evBoxOk 12 ⟨189, 197, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_29 :
    m4hi_11ba_evBoxOk 12 ⟨197, 205, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_30 :
    m4hi_11ba_evBoxOk 12 ⟨205, 213, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_31 :
    m4hi_11ba_evBoxOk 12 ⟨213, 221, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_32 :
    m4hi_11ba_evBoxOk 12 ⟨221, 229, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_33 :
    m4hi_11ba_evBoxOk 12 ⟨229, 237, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_34 :
    m4hi_11ba_evBoxOk 12 ⟨237, 245, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_35 :
    m4hi_11ba_evBoxOk 12 ⟨245, 253, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_36 :
    m4hi_11ba_evBoxOk 12 ⟨253, 261, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_37 :
    m4hi_11ba_evBoxOk 12 ⟨261, 269, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_38 :
    m4hi_11ba_evBoxOk 12 ⟨269, 277, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_39 :
    m4hi_11ba_evBoxOk 12 ⟨277, 285, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_40 :
    m4hi_11ba_evBoxOk 12 ⟨285, 293, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_41 :
    m4hi_11ba_evBoxOk 12 ⟨293, 309, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev12_42 :
    m4hi_11ba_evBoxOk 12 ⟨309, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_11ba_ev12_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      12 40 1 13 1 m4hi_11ba_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev12_42 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
