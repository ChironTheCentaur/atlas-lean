/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbabCore

/-!
# Mixed Even Chunk 5 for `[0.509,0.50975]x[1.23875,1.24]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..16]` for `m5a_08bbab` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_08bbab_ev12_0 :
    m5a_08bbab_evBoxOk 12 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_1 :
    m5a_08bbab_evBoxOk 12 ⟨53, 54, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_2 :
    m5a_08bbab_evBoxOk 12 ⟨54, 55, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_3 :
    m5a_08bbab_evBoxOk 12 ⟨55, 56, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_4 :
    m5a_08bbab_evBoxOk 12 ⟨56, 57, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_5 :
    m5a_08bbab_evBoxOk 12 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_6 :
    m5a_08bbab_evBoxOk 12 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_7 :
    m5a_08bbab_evBoxOk 12 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_8 :
    m5a_08bbab_evBoxOk 12 ⟨60, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_9 :
    m5a_08bbab_evBoxOk 12 ⟨61, 62, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_10 :
    m5a_08bbab_evBoxOk 12 ⟨62, 63, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_11 :
    m5a_08bbab_evBoxOk 12 ⟨63, 64, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_12 :
    m5a_08bbab_evBoxOk 12 ⟨64, 65, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_13 :
    m5a_08bbab_evBoxOk 12 ⟨65, 66, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_14 :
    m5a_08bbab_evBoxOk 12 ⟨66, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_15 :
    m5a_08bbab_evBoxOk 12 ⟨67, 68, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_16 :
    m5a_08bbab_evBoxOk 12 ⟨68, 69, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_17 :
    m5a_08bbab_evBoxOk 12 ⟨69, 71, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_18 :
    m5a_08bbab_evBoxOk 12 ⟨71, 73, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_19 :
    m5a_08bbab_evBoxOk 12 ⟨73, 75, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_20 :
    m5a_08bbab_evBoxOk 12 ⟨75, 77, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_21 :
    m5a_08bbab_evBoxOk 12 ⟨77, 79, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_22 :
    m5a_08bbab_evBoxOk 12 ⟨79, 81, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_23 :
    m5a_08bbab_evBoxOk 12 ⟨81, 83, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_24 :
    m5a_08bbab_evBoxOk 12 ⟨83, 85, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_25 :
    m5a_08bbab_evBoxOk 12 ⟨85, 87, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_26 :
    m5a_08bbab_evBoxOk 12 ⟨87, 89, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_27 :
    m5a_08bbab_evBoxOk 12 ⟨89, 93, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_28 :
    m5a_08bbab_evBoxOk 12 ⟨93, 97, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_29 :
    m5a_08bbab_evBoxOk 12 ⟨97, 101, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_30 :
    m5a_08bbab_evBoxOk 12 ⟨101, 105, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_31 :
    m5a_08bbab_evBoxOk 12 ⟨105, 109, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_32 :
    m5a_08bbab_evBoxOk 12 ⟨109, 113, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_33 :
    m5a_08bbab_evBoxOk 12 ⟨113, 117, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_34 :
    m5a_08bbab_evBoxOk 12 ⟨117, 121, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_35 :
    m5a_08bbab_evBoxOk 12 ⟨121, 125, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_36 :
    m5a_08bbab_evBoxOk 12 ⟨125, 129, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_37 :
    m5a_08bbab_evBoxOk 12 ⟨129, 133, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_38 :
    m5a_08bbab_evBoxOk 12 ⟨133, 137, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_39 :
    m5a_08bbab_evBoxOk 12 ⟨137, 141, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_40 :
    m5a_08bbab_evBoxOk 12 ⟨141, 145, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_41 :
    m5a_08bbab_evBoxOk 12 ⟨145, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_42 :
    m5a_08bbab_evBoxOk 12 ⟨149, 157, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev12_43 :
    m5a_08bbab_evBoxOk 12 ⟨157, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_08bbab_ev12_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbab_m11 m5a_08bbab_m12 m5a_08bbab_m22
      m5a_08bbab_m11Col m5a_08bbab_m12Col m5a_08bbab_m22Col
      m5a_08bbab_hsI m5a_08bbab_hσI m5a_08bbab_heI
      12 40 1 13 1 m5a_08bbab_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev12_43 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_08bbab_ev14_0 :
    m5a_08bbab_evBoxOk 14 ⟨60, 61, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_1 :
    m5a_08bbab_evBoxOk 14 ⟨61, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_2 :
    m5a_08bbab_evBoxOk 14 ⟨63, 65, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_3 :
    m5a_08bbab_evBoxOk 14 ⟨65, 67, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_4 :
    m5a_08bbab_evBoxOk 14 ⟨67, 68, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_5 :
    m5a_08bbab_evBoxOk 14 ⟨68, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_6 :
    m5a_08bbab_evBoxOk 14 ⟨69, 70, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_7 :
    m5a_08bbab_evBoxOk 14 ⟨70, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_8 :
    m5a_08bbab_evBoxOk 14 ⟨71, 72, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_9 :
    m5a_08bbab_evBoxOk 14 ⟨72, 73, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_10 :
    m5a_08bbab_evBoxOk 14 ⟨73, 74, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_11 :
    m5a_08bbab_evBoxOk 14 ⟨74, 75, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_12 :
    m5a_08bbab_evBoxOk 14 ⟨75, 76, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_13 :
    m5a_08bbab_evBoxOk 14 ⟨76, 77, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_14 :
    m5a_08bbab_evBoxOk 14 ⟨77, 79, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_15 :
    m5a_08bbab_evBoxOk 14 ⟨79, 81, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_16 :
    m5a_08bbab_evBoxOk 14 ⟨81, 83, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_17 :
    m5a_08bbab_evBoxOk 14 ⟨83, 85, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_18 :
    m5a_08bbab_evBoxOk 14 ⟨85, 87, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_19 :
    m5a_08bbab_evBoxOk 14 ⟨87, 89, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_20 :
    m5a_08bbab_evBoxOk 14 ⟨89, 91, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_21 :
    m5a_08bbab_evBoxOk 14 ⟨91, 93, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_22 :
    m5a_08bbab_evBoxOk 14 ⟨93, 95, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_23 :
    m5a_08bbab_evBoxOk 14 ⟨95, 99, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_24 :
    m5a_08bbab_evBoxOk 14 ⟨99, 103, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_25 :
    m5a_08bbab_evBoxOk 14 ⟨103, 107, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_26 :
    m5a_08bbab_evBoxOk 14 ⟨107, 111, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_27 :
    m5a_08bbab_evBoxOk 14 ⟨111, 115, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_28 :
    m5a_08bbab_evBoxOk 14 ⟨115, 119, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_29 :
    m5a_08bbab_evBoxOk 14 ⟨119, 123, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_30 :
    m5a_08bbab_evBoxOk 14 ⟨123, 127, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_31 :
    m5a_08bbab_evBoxOk 14 ⟨127, 131, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_32 :
    m5a_08bbab_evBoxOk 14 ⟨131, 135, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_33 :
    m5a_08bbab_evBoxOk 14 ⟨135, 139, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_34 :
    m5a_08bbab_evBoxOk 14 ⟨139, 143, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_35 :
    m5a_08bbab_evBoxOk 14 ⟨143, 147, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_36 :
    m5a_08bbab_evBoxOk 14 ⟨147, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_37 :
    m5a_08bbab_evBoxOk 14 ⟨151, 159, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev14_38 :
    m5a_08bbab_evBoxOk 14 ⟨159, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_08bbab_ev14_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbab_m11 m5a_08bbab_m12 m5a_08bbab_m22
      m5a_08bbab_m11Col m5a_08bbab_m12Col m5a_08bbab_m22Col
      m5a_08bbab_hsI m5a_08bbab_hσI m5a_08bbab_heI
      14 40 1 15 1 m5a_08bbab_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev14_38 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_08bbab_ev16_0 :
    m5a_08bbab_evBoxOk 16 ⟨34, 35, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_1 :
    m5a_08bbab_evBoxOk 16 ⟨35, 36, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_2 :
    m5a_08bbab_evBoxOk 16 ⟨36, 37, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_3 :
    m5a_08bbab_evBoxOk 16 ⟨37, 38, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_4 :
    m5a_08bbab_evBoxOk 16 ⟨76, 77, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_5 :
    m5a_08bbab_evBoxOk 16 ⟨77, 78, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_6 :
    m5a_08bbab_evBoxOk 16 ⟨78, 79, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_7 :
    m5a_08bbab_evBoxOk 16 ⟨79, 80, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_8 :
    m5a_08bbab_evBoxOk 16 ⟨80, 81, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_9 :
    m5a_08bbab_evBoxOk 16 ⟨81, 82, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_10 :
    m5a_08bbab_evBoxOk 16 ⟨82, 83, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_11 :
    m5a_08bbab_evBoxOk 16 ⟨83, 84, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_12 :
    m5a_08bbab_evBoxOk 16 ⟨42, 43, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_13 :
    m5a_08bbab_evBoxOk 16 ⟨43, 44, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_14 :
    m5a_08bbab_evBoxOk 16 ⟨44, 45, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_15 :
    m5a_08bbab_evBoxOk 16 ⟨45, 46, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_16 :
    m5a_08bbab_evBoxOk 16 ⟨46, 47, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_17 :
    m5a_08bbab_evBoxOk 16 ⟨47, 48, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_18 :
    m5a_08bbab_evBoxOk 16 ⟨48, 49, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_19 :
    m5a_08bbab_evBoxOk 16 ⟨49, 50, 2, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_20 :
    m5a_08bbab_evBoxOk 16 ⟨25, 26, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_21 :
    m5a_08bbab_evBoxOk 16 ⟨26, 27, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_22 :
    m5a_08bbab_evBoxOk 16 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_23 :
    m5a_08bbab_evBoxOk 16 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_24 :
    m5a_08bbab_evBoxOk 16 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_25 :
    m5a_08bbab_evBoxOk 16 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_26 :
    m5a_08bbab_evBoxOk 16 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_27 :
    m5a_08bbab_evBoxOk 16 ⟨32, 33, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_28 :
    m5a_08bbab_evBoxOk 16 ⟨33, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_29 :
    m5a_08bbab_evBoxOk 16 ⟨34, 35, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_30 :
    m5a_08bbab_evBoxOk 16 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_31 :
    m5a_08bbab_evBoxOk 16 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_32 :
    m5a_08bbab_evBoxOk 16 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_ev16_33 :
    m5a_08bbab_evBoxOk 16 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m5a_08bbab_ev16_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbab_m11 m5a_08bbab_m12 m5a_08bbab_m22
      m5a_08bbab_m11Col m5a_08bbab_m12Col m5a_08bbab_m22Col
      m5a_08bbab_hsI m5a_08bbab_hσI m5a_08bbab_heI
      16 40 1 17 1 m5a_08bbab_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_ev16_33 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
