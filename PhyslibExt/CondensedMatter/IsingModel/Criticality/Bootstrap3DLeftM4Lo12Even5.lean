/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo12Core

/-!
# Mixed Even Chunk 5 for `[0.506,0.507]x[1.24,1.2475]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..12]` for `m4lo_12` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_12_ev10_0 :
    m4lo_12_evBoxOk 10 ⟨44, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_1 :
    m4lo_12_evBoxOk 10 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_2 :
    m4lo_12_evBoxOk 10 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_3 :
    m4lo_12_evBoxOk 10 ⟨47, 48, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_4 :
    m4lo_12_evBoxOk 10 ⟨96, 97, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_5 :
    m4lo_12_evBoxOk 10 ⟨97, 98, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_6 :
    m4lo_12_evBoxOk 10 ⟨98, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_7 :
    m4lo_12_evBoxOk 10 ⟨99, 100, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_8 :
    m4lo_12_evBoxOk 10 ⟨100, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_9 :
    m4lo_12_evBoxOk 10 ⟨101, 102, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_10 :
    m4lo_12_evBoxOk 10 ⟨102, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_11 :
    m4lo_12_evBoxOk 10 ⟨103, 104, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_12 :
    m4lo_12_evBoxOk 10 ⟨104, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_13 :
    m4lo_12_evBoxOk 10 ⟨105, 107, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_14 :
    m4lo_12_evBoxOk 10 ⟨107, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_15 :
    m4lo_12_evBoxOk 10 ⟨109, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_16 :
    m4lo_12_evBoxOk 10 ⟨111, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_17 :
    m4lo_12_evBoxOk 10 ⟨113, 115, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_18 :
    m4lo_12_evBoxOk 10 ⟨115, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_19 :
    m4lo_12_evBoxOk 10 ⟨117, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_20 :
    m4lo_12_evBoxOk 10 ⟨119, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_21 :
    m4lo_12_evBoxOk 10 ⟨121, 125, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_22 :
    m4lo_12_evBoxOk 10 ⟨125, 129, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_23 :
    m4lo_12_evBoxOk 10 ⟨129, 133, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_24 :
    m4lo_12_evBoxOk 10 ⟨133, 137, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_25 :
    m4lo_12_evBoxOk 10 ⟨137, 141, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_26 :
    m4lo_12_evBoxOk 10 ⟨141, 145, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_27 :
    m4lo_12_evBoxOk 10 ⟨145, 149, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_28 :
    m4lo_12_evBoxOk 10 ⟨149, 153, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_29 :
    m4lo_12_evBoxOk 10 ⟨153, 157, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_30 :
    m4lo_12_evBoxOk 10 ⟨157, 161, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_31 :
    m4lo_12_evBoxOk 10 ⟨161, 165, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_32 :
    m4lo_12_evBoxOk 10 ⟨165, 169, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_33 :
    m4lo_12_evBoxOk 10 ⟨169, 177, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_34 :
    m4lo_12_evBoxOk 10 ⟨177, 185, 8, 9, 5, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_35 :
    m4lo_12_evBoxOk 10 ⟨185, 193, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_36 :
    m4lo_12_evBoxOk 10 ⟨193, 201, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_37 :
    m4lo_12_evBoxOk 10 ⟨201, 209, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_38 :
    m4lo_12_evBoxOk 10 ⟨209, 217, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_39 :
    m4lo_12_evBoxOk 10 ⟨217, 225, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_40 :
    m4lo_12_evBoxOk 10 ⟨225, 233, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_41 :
    m4lo_12_evBoxOk 10 ⟨233, 241, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_42 :
    m4lo_12_evBoxOk 10 ⟨241, 249, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_43 :
    m4lo_12_evBoxOk 10 ⟨249, 257, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_44 :
    m4lo_12_evBoxOk 10 ⟨257, 265, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_45 :
    m4lo_12_evBoxOk 10 ⟨265, 273, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_46 :
    m4lo_12_evBoxOk 10 ⟨273, 281, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_47 :
    m4lo_12_evBoxOk 10 ⟨281, 289, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_48 :
    m4lo_12_evBoxOk 10 ⟨289, 297, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_49 :
    m4lo_12_evBoxOk 10 ⟨297, 313, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev10_50 :
    m4lo_12_evBoxOk 10 ⟨313, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4lo_12_ev10_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_12_m11 m4lo_12_m12 m4lo_12_m22
      m4lo_12_m11Col m4lo_12_m12Col m4lo_12_m22Col
      m4lo_12_hsI m4lo_12_hσI m4lo_12_heI
      10 40 1 11 1 m4lo_12_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev10_50 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4lo_12_ev12_0 :
    m4lo_12_evBoxOk 12 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_1 :
    m4lo_12_evBoxOk 12 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_2 :
    m4lo_12_evBoxOk 12 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_3 :
    m4lo_12_evBoxOk 12 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_4 :
    m4lo_12_evBoxOk 12 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_5 :
    m4lo_12_evBoxOk 12 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_6 :
    m4lo_12_evBoxOk 12 ⟨58, 59, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_7 :
    m4lo_12_evBoxOk 12 ⟨59, 60, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_8 :
    m4lo_12_evBoxOk 12 ⟨60, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_9 :
    m4lo_12_evBoxOk 12 ⟨61, 62, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_10 :
    m4lo_12_evBoxOk 12 ⟨62, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_11 :
    m4lo_12_evBoxOk 12 ⟨63, 64, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_12 :
    m4lo_12_evBoxOk 12 ⟨64, 65, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_13 :
    m4lo_12_evBoxOk 12 ⟨65, 66, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_14 :
    m4lo_12_evBoxOk 12 ⟨33, 34, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_15 :
    m4lo_12_evBoxOk 12 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_16 :
    m4lo_12_evBoxOk 12 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_17 :
    m4lo_12_evBoxOk 12 ⟨36, 37, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_18 :
    m4lo_12_evBoxOk 12 ⟨37, 38, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_19 :
    m4lo_12_evBoxOk 12 ⟨38, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_20 :
    m4lo_12_evBoxOk 12 ⟨39, 40, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_21 :
    m4lo_12_evBoxOk 12 ⟨40, 41, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_22 :
    m4lo_12_evBoxOk 12 ⟨41, 42, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_23 :
    m4lo_12_evBoxOk 12 ⟨42, 43, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_24 :
    m4lo_12_evBoxOk 12 ⟨43, 45, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_25 :
    m4lo_12_evBoxOk 12 ⟨45, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_26 :
    m4lo_12_evBoxOk 12 ⟨47, 49, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_27 :
    m4lo_12_evBoxOk 12 ⟨49, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_28 :
    m4lo_12_evBoxOk 12 ⟨51, 53, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_29 :
    m4lo_12_evBoxOk 12 ⟨53, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_30 :
    m4lo_12_evBoxOk 12 ⟨55, 57, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_31 :
    m4lo_12_evBoxOk 12 ⟨57, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_32 :
    m4lo_12_evBoxOk 12 ⟨59, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_33 :
    m4lo_12_evBoxOk 12 ⟨61, 63, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_34 :
    m4lo_12_evBoxOk 12 ⟨63, 65, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_35 :
    m4lo_12_evBoxOk 12 ⟨65, 67, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_36 :
    m4lo_12_evBoxOk 12 ⟨67, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_37 :
    m4lo_12_evBoxOk 12 ⟨69, 71, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_38 :
    m4lo_12_evBoxOk 12 ⟨71, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_39 :
    m4lo_12_evBoxOk 12 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_40 :
    m4lo_12_evBoxOk 12 ⟨75, 79, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_12_ev12_41 :
    m4lo_12_evBoxOk 12 ⟨79, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4lo_12_ev12_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_12_m11 m4lo_12_m12 m4lo_12_m22
      m4lo_12_m11Col m4lo_12_m12Col m4lo_12_m22Col
      m4lo_12_hsI m4lo_12_hσI m4lo_12_heI
      12 40 1 13 1 m4lo_12_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_12_ev12_41 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
