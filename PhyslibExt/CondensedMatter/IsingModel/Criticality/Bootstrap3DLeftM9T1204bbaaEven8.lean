/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204bbaaCore

/-!
# Mixed Even Chunk 8 for `[0.51675,0.516875]x[1.406,1.40625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..20]` for `m9t12_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_04bbaa_ev16_0 :
    m9t12_04bbaa_evBoxOk 16 ⟨68, 69, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_1 :
    m9t12_04bbaa_evBoxOk 16 ⟨69, 70, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_2 :
    m9t12_04bbaa_evBoxOk 16 ⟨70, 71, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_3 :
    m9t12_04bbaa_evBoxOk 16 ⟨71, 72, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_4 :
    m9t12_04bbaa_evBoxOk 16 ⟨72, 73, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_5 :
    m9t12_04bbaa_evBoxOk 16 ⟨73, 74, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_6 :
    m9t12_04bbaa_evBoxOk 16 ⟨74, 75, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_7 :
    m9t12_04bbaa_evBoxOk 16 ⟨75, 76, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_8 :
    m9t12_04bbaa_evBoxOk 16 ⟨76, 77, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_9 :
    m9t12_04bbaa_evBoxOk 16 ⟨77, 78, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_10 :
    m9t12_04bbaa_evBoxOk 16 ⟨78, 79, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_11 :
    m9t12_04bbaa_evBoxOk 16 ⟨79, 80, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_12 :
    m9t12_04bbaa_evBoxOk 16 ⟨40, 41, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_13 :
    m9t12_04bbaa_evBoxOk 16 ⟨41, 42, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_14 :
    m9t12_04bbaa_evBoxOk 16 ⟨42, 43, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_15 :
    m9t12_04bbaa_evBoxOk 16 ⟨43, 44, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_16 :
    m9t12_04bbaa_evBoxOk 16 ⟨44, 45, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_17 :
    m9t12_04bbaa_evBoxOk 16 ⟨45, 46, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_18 :
    m9t12_04bbaa_evBoxOk 16 ⟨46, 47, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_19 :
    m9t12_04bbaa_evBoxOk 16 ⟨47, 48, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_20 :
    m9t12_04bbaa_evBoxOk 16 ⟨48, 49, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_21 :
    m9t12_04bbaa_evBoxOk 16 ⟨49, 50, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_22 :
    m9t12_04bbaa_evBoxOk 16 ⟨50, 51, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_23 :
    m9t12_04bbaa_evBoxOk 16 ⟨51, 52, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_24 :
    m9t12_04bbaa_evBoxOk 16 ⟨52, 53, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_25 :
    m9t12_04bbaa_evBoxOk 16 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_26 :
    m9t12_04bbaa_evBoxOk 16 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_27 :
    m9t12_04bbaa_evBoxOk 16 ⟨55, 56, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_28 :
    m9t12_04bbaa_evBoxOk 16 ⟨56, 57, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_29 :
    m9t12_04bbaa_evBoxOk 16 ⟨57, 58, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_30 :
    m9t12_04bbaa_evBoxOk 16 ⟨58, 59, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_31 :
    m9t12_04bbaa_evBoxOk 16 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_32 :
    m9t12_04bbaa_evBoxOk 16 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_33 :
    m9t12_04bbaa_evBoxOk 16 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_34 :
    m9t12_04bbaa_evBoxOk 16 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_35 :
    m9t12_04bbaa_evBoxOk 16 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_36 :
    m9t12_04bbaa_evBoxOk 16 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_37 :
    m9t12_04bbaa_evBoxOk 16 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_38 :
    m9t12_04bbaa_evBoxOk 16 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_39 :
    m9t12_04bbaa_evBoxOk 16 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_40 :
    m9t12_04bbaa_evBoxOk 16 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_41 :
    m9t12_04bbaa_evBoxOk 16 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_42 :
    m9t12_04bbaa_evBoxOk 16 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_43 :
    m9t12_04bbaa_evBoxOk 16 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_44 :
    m9t12_04bbaa_evBoxOk 16 ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_45 :
    m9t12_04bbaa_evBoxOk 16 ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_46 :
    m9t12_04bbaa_evBoxOk 16 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_47 :
    m9t12_04bbaa_evBoxOk 16 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_48 :
    m9t12_04bbaa_evBoxOk 16 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_49 :
    m9t12_04bbaa_evBoxOk 16 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_50 :
    m9t12_04bbaa_evBoxOk 16 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_51 :
    m9t12_04bbaa_evBoxOk 16 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_52 :
    m9t12_04bbaa_evBoxOk 16 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_53 :
    m9t12_04bbaa_evBoxOk 16 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_54 :
    m9t12_04bbaa_evBoxOk 16 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev16_55 :
    m9t12_04bbaa_evBoxOk 16 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t12_04bbaa_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbaa_m11 m9t12_04bbaa_m12 m9t12_04bbaa_m22
      m9t12_04bbaa_m11Col m9t12_04bbaa_m12Col m9t12_04bbaa_m22Col
      m9t12_04bbaa_hsI m9t12_04bbaa_hσI m9t12_04bbaa_heI
      16 48 1 17 1 m9t12_04bbaa_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev16_55 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbaa_ev18_0 :
    m9t12_04bbaa_evBoxOk 18 ⟨76, 77, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_1 :
    m9t12_04bbaa_evBoxOk 18 ⟨77, 79, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_2 :
    m9t12_04bbaa_evBoxOk 18 ⟨79, 81, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_3 :
    m9t12_04bbaa_evBoxOk 18 ⟨81, 83, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_4 :
    m9t12_04bbaa_evBoxOk 18 ⟨83, 85, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_5 :
    m9t12_04bbaa_evBoxOk 18 ⟨85, 87, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_6 :
    m9t12_04bbaa_evBoxOk 18 ⟨87, 89, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_7 :
    m9t12_04bbaa_evBoxOk 18 ⟨89, 91, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_8 :
    m9t12_04bbaa_evBoxOk 18 ⟨91, 93, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_9 :
    m9t12_04bbaa_evBoxOk 18 ⟨93, 95, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_10 :
    m9t12_04bbaa_evBoxOk 18 ⟨95, 97, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_11 :
    m9t12_04bbaa_evBoxOk 18 ⟨97, 99, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_12 :
    m9t12_04bbaa_evBoxOk 18 ⟨99, 101, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_13 :
    m9t12_04bbaa_evBoxOk 18 ⟨101, 103, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_14 :
    m9t12_04bbaa_evBoxOk 18 ⟨103, 105, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_15 :
    m9t12_04bbaa_evBoxOk 18 ⟨105, 107, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_16 :
    m9t12_04bbaa_evBoxOk 18 ⟨107, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_17 :
    m9t12_04bbaa_evBoxOk 18 ⟨109, 111, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_18 :
    m9t12_04bbaa_evBoxOk 18 ⟨111, 113, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_19 :
    m9t12_04bbaa_evBoxOk 18 ⟨113, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_20 :
    m9t12_04bbaa_evBoxOk 18 ⟨115, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_21 :
    m9t12_04bbaa_evBoxOk 18 ⟨117, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_22 :
    m9t12_04bbaa_evBoxOk 18 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_23 :
    m9t12_04bbaa_evBoxOk 18 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_24 :
    m9t12_04bbaa_evBoxOk 18 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_25 :
    m9t12_04bbaa_evBoxOk 18 ⟨125, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_26 :
    m9t12_04bbaa_evBoxOk 18 ⟨127, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_27 :
    m9t12_04bbaa_evBoxOk 18 ⟨129, 131, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_28 :
    m9t12_04bbaa_evBoxOk 18 ⟨131, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_29 :
    m9t12_04bbaa_evBoxOk 18 ⟨133, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_30 :
    m9t12_04bbaa_evBoxOk 18 ⟨135, 137, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_31 :
    m9t12_04bbaa_evBoxOk 18 ⟨137, 139, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_32 :
    m9t12_04bbaa_evBoxOk 18 ⟨139, 141, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_33 :
    m9t12_04bbaa_evBoxOk 18 ⟨141, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_34 :
    m9t12_04bbaa_evBoxOk 18 ⟨143, 145, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_35 :
    m9t12_04bbaa_evBoxOk 18 ⟨145, 147, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_36 :
    m9t12_04bbaa_evBoxOk 18 ⟨147, 149, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_37 :
    m9t12_04bbaa_evBoxOk 18 ⟨149, 153, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_38 :
    m9t12_04bbaa_evBoxOk 18 ⟨153, 157, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_39 :
    m9t12_04bbaa_evBoxOk 18 ⟨157, 161, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_40 :
    m9t12_04bbaa_evBoxOk 18 ⟨161, 165, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_41 :
    m9t12_04bbaa_evBoxOk 18 ⟨165, 169, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_42 :
    m9t12_04bbaa_evBoxOk 18 ⟨169, 173, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_43 :
    m9t12_04bbaa_evBoxOk 18 ⟨173, 177, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_44 :
    m9t12_04bbaa_evBoxOk 18 ⟨177, 181, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_45 :
    m9t12_04bbaa_evBoxOk 18 ⟨181, 185, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_46 :
    m9t12_04bbaa_evBoxOk 18 ⟨370, 377, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev18_47 :
    m9t12_04bbaa_evBoxOk 18 ⟨377, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t12_04bbaa_ev18_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbaa_m11 m9t12_04bbaa_m12 m9t12_04bbaa_m22
      m9t12_04bbaa_m11Col m9t12_04bbaa_m12Col m9t12_04bbaa_m22Col
      m9t12_04bbaa_hsI m9t12_04bbaa_hσI m9t12_04bbaa_heI
      18 48 1 19 1 m9t12_04bbaa_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev18_47 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbaa_ev20_0 :
    m9t12_04bbaa_evBoxOk 20 ⟨42, 43, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_1 :
    m9t12_04bbaa_evBoxOk 20 ⟨43, 44, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_2 :
    m9t12_04bbaa_evBoxOk 20 ⟨44, 45, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_3 :
    m9t12_04bbaa_evBoxOk 20 ⟨45, 46, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_4 :
    m9t12_04bbaa_evBoxOk 20 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_5 :
    m9t12_04bbaa_evBoxOk 20 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_6 :
    m9t12_04bbaa_evBoxOk 20 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_7 :
    m9t12_04bbaa_evBoxOk 20 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_8 :
    m9t12_04bbaa_evBoxOk 20 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_9 :
    m9t12_04bbaa_evBoxOk 20 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_10 :
    m9t12_04bbaa_evBoxOk 20 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_11 :
    m9t12_04bbaa_evBoxOk 20 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_12 :
    m9t12_04bbaa_evBoxOk 20 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_13 :
    m9t12_04bbaa_evBoxOk 20 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_14 :
    m9t12_04bbaa_evBoxOk 20 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_15 :
    m9t12_04bbaa_evBoxOk 20 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_16 :
    m9t12_04bbaa_evBoxOk 20 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_17 :
    m9t12_04bbaa_evBoxOk 20 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_18 :
    m9t12_04bbaa_evBoxOk 20 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_19 :
    m9t12_04bbaa_evBoxOk 20 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_20 :
    m9t12_04bbaa_evBoxOk 20 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_21 :
    m9t12_04bbaa_evBoxOk 20 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_22 :
    m9t12_04bbaa_evBoxOk 20 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_23 :
    m9t12_04bbaa_evBoxOk 20 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_24 :
    m9t12_04bbaa_evBoxOk 20 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_25 :
    m9t12_04bbaa_evBoxOk 20 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_26 :
    m9t12_04bbaa_evBoxOk 20 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_27 :
    m9t12_04bbaa_evBoxOk 20 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_28 :
    m9t12_04bbaa_evBoxOk 20 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_29 :
    m9t12_04bbaa_evBoxOk 20 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_30 :
    m9t12_04bbaa_evBoxOk 20 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_31 :
    m9t12_04bbaa_evBoxOk 20 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_32 :
    m9t12_04bbaa_evBoxOk 20 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_33 :
    m9t12_04bbaa_evBoxOk 20 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_34 :
    m9t12_04bbaa_evBoxOk 20 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_35 :
    m9t12_04bbaa_evBoxOk 20 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_36 :
    m9t12_04bbaa_evBoxOk 20 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_37 :
    m9t12_04bbaa_evBoxOk 20 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_38 :
    m9t12_04bbaa_evBoxOk 20 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_39 :
    m9t12_04bbaa_evBoxOk 20 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_40 :
    m9t12_04bbaa_evBoxOk 20 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_41 :
    m9t12_04bbaa_evBoxOk 20 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_42 :
    m9t12_04bbaa_evBoxOk 20 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_43 :
    m9t12_04bbaa_evBoxOk 20 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaa_ev20_44 :
    m9t12_04bbaa_evBoxOk 20 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t12_04bbaa_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbaa_m11 m9t12_04bbaa_m12 m9t12_04bbaa_m22
      m9t12_04bbaa_m11Col m9t12_04bbaa_m12Col m9t12_04bbaa_m22Col
      m9t12_04bbaa_hsI m9t12_04bbaa_hσI m9t12_04bbaa_heI
      20 48 1 21 1 m9t12_04bbaa_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaa_ev20_44 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
