/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo19Core

/-!
# Mixed Even Chunk 5 for `[0.507,0.508]x[1.1875,1.195]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..12]` for `m4lo_19` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_19_ev10_0 :
    m4lo_19_evBoxOk 10 ⟨44, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_1 :
    m4lo_19_evBoxOk 10 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_2 :
    m4lo_19_evBoxOk 10 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_3 :
    m4lo_19_evBoxOk 10 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_4 :
    m4lo_19_evBoxOk 10 ⟨48, 49, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_5 :
    m4lo_19_evBoxOk 10 ⟨98, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_6 :
    m4lo_19_evBoxOk 10 ⟨99, 100, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_7 :
    m4lo_19_evBoxOk 10 ⟨100, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_8 :
    m4lo_19_evBoxOk 10 ⟨101, 102, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_9 :
    m4lo_19_evBoxOk 10 ⟨102, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_10 :
    m4lo_19_evBoxOk 10 ⟨103, 105, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_11 :
    m4lo_19_evBoxOk 10 ⟨105, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_12 :
    m4lo_19_evBoxOk 10 ⟨107, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_13 :
    m4lo_19_evBoxOk 10 ⟨109, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_14 :
    m4lo_19_evBoxOk 10 ⟨111, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_15 :
    m4lo_19_evBoxOk 10 ⟨113, 115, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_16 :
    m4lo_19_evBoxOk 10 ⟨115, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_17 :
    m4lo_19_evBoxOk 10 ⟨117, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_18 :
    m4lo_19_evBoxOk 10 ⟨119, 123, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_19 :
    m4lo_19_evBoxOk 10 ⟨123, 127, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_20 :
    m4lo_19_evBoxOk 10 ⟨127, 131, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_21 :
    m4lo_19_evBoxOk 10 ⟨131, 135, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_22 :
    m4lo_19_evBoxOk 10 ⟨135, 139, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_23 :
    m4lo_19_evBoxOk 10 ⟨139, 143, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_24 :
    m4lo_19_evBoxOk 10 ⟨143, 147, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_25 :
    m4lo_19_evBoxOk 10 ⟨147, 151, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_26 :
    m4lo_19_evBoxOk 10 ⟨151, 155, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_27 :
    m4lo_19_evBoxOk 10 ⟨155, 159, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_28 :
    m4lo_19_evBoxOk 10 ⟨159, 163, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_29 :
    m4lo_19_evBoxOk 10 ⟨163, 167, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_30 :
    m4lo_19_evBoxOk 10 ⟨167, 175, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_31 :
    m4lo_19_evBoxOk 10 ⟨175, 183, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_32 :
    m4lo_19_evBoxOk 10 ⟨183, 191, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_33 :
    m4lo_19_evBoxOk 10 ⟨191, 199, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_34 :
    m4lo_19_evBoxOk 10 ⟨199, 207, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_35 :
    m4lo_19_evBoxOk 10 ⟨207, 215, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_36 :
    m4lo_19_evBoxOk 10 ⟨215, 223, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_37 :
    m4lo_19_evBoxOk 10 ⟨223, 231, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_38 :
    m4lo_19_evBoxOk 10 ⟨231, 239, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_39 :
    m4lo_19_evBoxOk 10 ⟨239, 247, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_40 :
    m4lo_19_evBoxOk 10 ⟨247, 255, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_41 :
    m4lo_19_evBoxOk 10 ⟨255, 263, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_42 :
    m4lo_19_evBoxOk 10 ⟨263, 271, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_43 :
    m4lo_19_evBoxOk 10 ⟨271, 279, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_44 :
    m4lo_19_evBoxOk 10 ⟨279, 287, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_45 :
    m4lo_19_evBoxOk 10 ⟨287, 295, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_46 :
    m4lo_19_evBoxOk 10 ⟨295, 311, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev10_47 :
    m4lo_19_evBoxOk 10 ⟨311, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4lo_19_ev10_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_19_m11 m4lo_19_m12 m4lo_19_m22
      m4lo_19_m11Col m4lo_19_m12Col m4lo_19_m22Col
      m4lo_19_hsI m4lo_19_hσI m4lo_19_heI
      10 40 1 11 1 m4lo_19_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev10_47 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m4lo_19_ev12_0 :
    m4lo_19_evBoxOk 12 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_1 :
    m4lo_19_evBoxOk 12 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_2 :
    m4lo_19_evBoxOk 12 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_3 :
    m4lo_19_evBoxOk 12 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_4 :
    m4lo_19_evBoxOk 12 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_5 :
    m4lo_19_evBoxOk 12 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_6 :
    m4lo_19_evBoxOk 12 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_7 :
    m4lo_19_evBoxOk 12 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_8 :
    m4lo_19_evBoxOk 12 ⟨60, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_9 :
    m4lo_19_evBoxOk 12 ⟨61, 62, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_10 :
    m4lo_19_evBoxOk 12 ⟨62, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_11 :
    m4lo_19_evBoxOk 12 ⟨63, 64, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_12 :
    m4lo_19_evBoxOk 12 ⟨64, 65, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_13 :
    m4lo_19_evBoxOk 12 ⟨65, 67, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_14 :
    m4lo_19_evBoxOk 12 ⟨67, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_15 :
    m4lo_19_evBoxOk 12 ⟨69, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_16 :
    m4lo_19_evBoxOk 12 ⟨71, 73, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_17 :
    m4lo_19_evBoxOk 12 ⟨73, 75, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_18 :
    m4lo_19_evBoxOk 12 ⟨75, 77, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_19 :
    m4lo_19_evBoxOk 12 ⟨77, 79, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_20 :
    m4lo_19_evBoxOk 12 ⟨79, 81, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_21 :
    m4lo_19_evBoxOk 12 ⟨81, 83, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_22 :
    m4lo_19_evBoxOk 12 ⟨83, 85, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_23 :
    m4lo_19_evBoxOk 12 ⟨85, 89, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_24 :
    m4lo_19_evBoxOk 12 ⟨89, 93, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_25 :
    m4lo_19_evBoxOk 12 ⟨93, 97, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_26 :
    m4lo_19_evBoxOk 12 ⟨97, 101, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_27 :
    m4lo_19_evBoxOk 12 ⟨101, 105, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_28 :
    m4lo_19_evBoxOk 12 ⟨105, 109, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_29 :
    m4lo_19_evBoxOk 12 ⟨109, 113, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_30 :
    m4lo_19_evBoxOk 12 ⟨113, 117, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_31 :
    m4lo_19_evBoxOk 12 ⟨117, 121, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_32 :
    m4lo_19_evBoxOk 12 ⟨121, 125, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_33 :
    m4lo_19_evBoxOk 12 ⟨125, 129, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_34 :
    m4lo_19_evBoxOk 12 ⟨129, 133, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_35 :
    m4lo_19_evBoxOk 12 ⟨133, 137, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_36 :
    m4lo_19_evBoxOk 12 ⟨137, 141, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_37 :
    m4lo_19_evBoxOk 12 ⟨141, 145, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_38 :
    m4lo_19_evBoxOk 12 ⟨145, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_39 :
    m4lo_19_evBoxOk 12 ⟨149, 157, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_19_ev12_40 :
    m4lo_19_evBoxOk 12 ⟨157, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4lo_19_ev12_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_19_m11 m4lo_19_m12 m4lo_19_m22
      m4lo_19_m11Col m4lo_19_m12Col m4lo_19_m22Col
      m4lo_19_hsI m4lo_19_hσI m4lo_19_heI
      12 40 1 13 1 m4lo_19_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_19_ev12_40 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
