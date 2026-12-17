/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03baCore

/-!
# Mixed Even Chunk 9 for `[0.51675,0.516875]x[1.39775,1.398]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..28]` for `m9t07s_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03ba_ev20_0 :
    m9t07s_03ba_evBoxOk 20 ⟨84, 85, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_1 :
    m9t07s_03ba_evBoxOk 20 ⟨85, 86, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_2 :
    m9t07s_03ba_evBoxOk 20 ⟨86, 87, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_3 :
    m9t07s_03ba_evBoxOk 20 ⟨87, 88, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_4 :
    m9t07s_03ba_evBoxOk 20 ⟨88, 89, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_5 :
    m9t07s_03ba_evBoxOk 20 ⟨89, 90, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_6 :
    m9t07s_03ba_evBoxOk 20 ⟨45, 46, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_7 :
    m9t07s_03ba_evBoxOk 20 ⟨46, 47, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_8 :
    m9t07s_03ba_evBoxOk 20 ⟨47, 48, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_9 :
    m9t07s_03ba_evBoxOk 20 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_10 :
    m9t07s_03ba_evBoxOk 20 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_11 :
    m9t07s_03ba_evBoxOk 20 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_12 :
    m9t07s_03ba_evBoxOk 20 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_13 :
    m9t07s_03ba_evBoxOk 20 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_14 :
    m9t07s_03ba_evBoxOk 20 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_15 :
    m9t07s_03ba_evBoxOk 20 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_16 :
    m9t07s_03ba_evBoxOk 20 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_17 :
    m9t07s_03ba_evBoxOk 20 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_18 :
    m9t07s_03ba_evBoxOk 20 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_19 :
    m9t07s_03ba_evBoxOk 20 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_20 :
    m9t07s_03ba_evBoxOk 20 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_21 :
    m9t07s_03ba_evBoxOk 20 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_22 :
    m9t07s_03ba_evBoxOk 20 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_23 :
    m9t07s_03ba_evBoxOk 20 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_24 :
    m9t07s_03ba_evBoxOk 20 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_25 :
    m9t07s_03ba_evBoxOk 20 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_26 :
    m9t07s_03ba_evBoxOk 20 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_27 :
    m9t07s_03ba_evBoxOk 20 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_28 :
    m9t07s_03ba_evBoxOk 20 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_29 :
    m9t07s_03ba_evBoxOk 20 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_30 :
    m9t07s_03ba_evBoxOk 20 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_31 :
    m9t07s_03ba_evBoxOk 20 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_32 :
    m9t07s_03ba_evBoxOk 20 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_33 :
    m9t07s_03ba_evBoxOk 20 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_34 :
    m9t07s_03ba_evBoxOk 20 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_35 :
    m9t07s_03ba_evBoxOk 20 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_36 :
    m9t07s_03ba_evBoxOk 20 ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_37 :
    m9t07s_03ba_evBoxOk 20 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_38 :
    m9t07s_03ba_evBoxOk 20 ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_39 :
    m9t07s_03ba_evBoxOk 20 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_40 :
    m9t07s_03ba_evBoxOk 20 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_41 :
    m9t07s_03ba_evBoxOk 20 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_42 :
    m9t07s_03ba_evBoxOk 20 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_43 :
    m9t07s_03ba_evBoxOk 20 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_44 :
    m9t07s_03ba_evBoxOk 20 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_45 :
    m9t07s_03ba_evBoxOk 20 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev20_46 :
    m9t07s_03ba_evBoxOk 20 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07s_03ba_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_m11 m9t07s_03ba_m12 m9t07s_03ba_m22
      m9t07s_03ba_m11Col m9t07s_03ba_m12Col m9t07s_03ba_m22Col
      m9t07s_03ba_hsI m9t07s_03ba_hσI m9t07s_03ba_heI
      20 48 1 21 1 m9t07s_03ba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev20_46 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07s_03ba_ev22_0 :
    m9t07s_03ba_evBoxOk 22 ⟨92, 93, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_1 :
    m9t07s_03ba_evBoxOk 22 ⟨93, 94, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_2 :
    m9t07s_03ba_evBoxOk 22 ⟨94, 95, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_3 :
    m9t07s_03ba_evBoxOk 22 ⟨95, 97, 4, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_4 :
    m9t07s_03ba_evBoxOk 22 ⟨97, 99, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_5 :
    m9t07s_03ba_evBoxOk 22 ⟨99, 101, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_6 :
    m9t07s_03ba_evBoxOk 22 ⟨101, 103, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_7 :
    m9t07s_03ba_evBoxOk 22 ⟨103, 105, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_8 :
    m9t07s_03ba_evBoxOk 22 ⟨105, 107, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_9 :
    m9t07s_03ba_evBoxOk 22 ⟨107, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_10 :
    m9t07s_03ba_evBoxOk 22 ⟨109, 111, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_11 :
    m9t07s_03ba_evBoxOk 22 ⟨111, 113, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_12 :
    m9t07s_03ba_evBoxOk 22 ⟨113, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_13 :
    m9t07s_03ba_evBoxOk 22 ⟨115, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_14 :
    m9t07s_03ba_evBoxOk 22 ⟨117, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_15 :
    m9t07s_03ba_evBoxOk 22 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_16 :
    m9t07s_03ba_evBoxOk 22 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_17 :
    m9t07s_03ba_evBoxOk 22 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_18 :
    m9t07s_03ba_evBoxOk 22 ⟨125, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_19 :
    m9t07s_03ba_evBoxOk 22 ⟨127, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_20 :
    m9t07s_03ba_evBoxOk 22 ⟨129, 131, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_21 :
    m9t07s_03ba_evBoxOk 22 ⟨131, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_22 :
    m9t07s_03ba_evBoxOk 22 ⟨133, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_23 :
    m9t07s_03ba_evBoxOk 22 ⟨135, 139, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_24 :
    m9t07s_03ba_evBoxOk 22 ⟨139, 143, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_25 :
    m9t07s_03ba_evBoxOk 22 ⟨143, 147, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_26 :
    m9t07s_03ba_evBoxOk 22 ⟨147, 151, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_27 :
    m9t07s_03ba_evBoxOk 22 ⟨151, 155, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_28 :
    m9t07s_03ba_evBoxOk 22 ⟨155, 159, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_29 :
    m9t07s_03ba_evBoxOk 22 ⟨159, 163, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_30 :
    m9t07s_03ba_evBoxOk 22 ⟨163, 167, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_31 :
    m9t07s_03ba_evBoxOk 22 ⟨167, 171, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_32 :
    m9t07s_03ba_evBoxOk 22 ⟨171, 175, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_33 :
    m9t07s_03ba_evBoxOk 22 ⟨175, 179, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_34 :
    m9t07s_03ba_evBoxOk 22 ⟨179, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_35 :
    m9t07s_03ba_evBoxOk 22 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev22_36 :
    m9t07s_03ba_evBoxOk 22 ⟨187, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m9t07s_03ba_ev22_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_m11 m9t07s_03ba_m12 m9t07s_03ba_m22
      m9t07s_03ba_m11Col m9t07s_03ba_m12Col m9t07s_03ba_m22Col
      m9t07s_03ba_hsI m9t07s_03ba_hσI m9t07s_03ba_heI
      22 48 1 23 1 m9t07s_03ba_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev22_36 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07s_03ba_ev24_0 :
    m9t07s_03ba_evBoxOk 24 ⟨100, 101, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_1 :
    m9t07s_03ba_evBoxOk 24 ⟨101, 102, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_2 :
    m9t07s_03ba_evBoxOk 24 ⟨51, 52, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_3 :
    m9t07s_03ba_evBoxOk 24 ⟨52, 53, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_4 :
    m9t07s_03ba_evBoxOk 24 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_5 :
    m9t07s_03ba_evBoxOk 24 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_6 :
    m9t07s_03ba_evBoxOk 24 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_7 :
    m9t07s_03ba_evBoxOk 24 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_8 :
    m9t07s_03ba_evBoxOk 24 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_9 :
    m9t07s_03ba_evBoxOk 24 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_10 :
    m9t07s_03ba_evBoxOk 24 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_11 :
    m9t07s_03ba_evBoxOk 24 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_12 :
    m9t07s_03ba_evBoxOk 24 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_13 :
    m9t07s_03ba_evBoxOk 24 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_14 :
    m9t07s_03ba_evBoxOk 24 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_15 :
    m9t07s_03ba_evBoxOk 24 ⟨32, 33, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_16 :
    m9t07s_03ba_evBoxOk 24 ⟨33, 34, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_17 :
    m9t07s_03ba_evBoxOk 24 ⟨34, 35, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_18 :
    m9t07s_03ba_evBoxOk 24 ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_19 :
    m9t07s_03ba_evBoxOk 24 ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_20 :
    m9t07s_03ba_evBoxOk 24 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_21 :
    m9t07s_03ba_evBoxOk 24 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_22 :
    m9t07s_03ba_evBoxOk 24 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_23 :
    m9t07s_03ba_evBoxOk 24 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_24 :
    m9t07s_03ba_evBoxOk 24 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_25 :
    m9t07s_03ba_evBoxOk 24 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_26 :
    m9t07s_03ba_evBoxOk 24 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_27 :
    m9t07s_03ba_evBoxOk 24 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_28 :
    m9t07s_03ba_evBoxOk 24 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_29 :
    m9t07s_03ba_evBoxOk 24 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev24_30 :
    m9t07s_03ba_evBoxOk 24 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07s_03ba_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_m11 m9t07s_03ba_m12 m9t07s_03ba_m22
      m9t07s_03ba_m11Col m9t07s_03ba_m12Col m9t07s_03ba_m22Col
      m9t07s_03ba_hsI m9t07s_03ba_hσI m9t07s_03ba_heI
      24 48 1 25 1 m9t07s_03ba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev24_30 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07s_03ba_ev26_0 :
    m9t07s_03ba_evBoxOk 26 ⟨108, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_1 :
    m9t07s_03ba_evBoxOk 26 ⟨109, 111, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_2 :
    m9t07s_03ba_evBoxOk 26 ⟨111, 113, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_3 :
    m9t07s_03ba_evBoxOk 26 ⟨113, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_4 :
    m9t07s_03ba_evBoxOk 26 ⟨115, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_5 :
    m9t07s_03ba_evBoxOk 26 ⟨117, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_6 :
    m9t07s_03ba_evBoxOk 26 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_7 :
    m9t07s_03ba_evBoxOk 26 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_8 :
    m9t07s_03ba_evBoxOk 26 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_9 :
    m9t07s_03ba_evBoxOk 26 ⟨125, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_10 :
    m9t07s_03ba_evBoxOk 26 ⟨127, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_11 :
    m9t07s_03ba_evBoxOk 26 ⟨129, 133, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_12 :
    m9t07s_03ba_evBoxOk 26 ⟨133, 137, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_13 :
    m9t07s_03ba_evBoxOk 26 ⟨137, 141, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_14 :
    m9t07s_03ba_evBoxOk 26 ⟨141, 145, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_15 :
    m9t07s_03ba_evBoxOk 26 ⟨145, 149, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_16 :
    m9t07s_03ba_evBoxOk 26 ⟨149, 153, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_17 :
    m9t07s_03ba_evBoxOk 26 ⟨153, 157, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_18 :
    m9t07s_03ba_evBoxOk 26 ⟨157, 161, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_19 :
    m9t07s_03ba_evBoxOk 26 ⟨161, 165, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_20 :
    m9t07s_03ba_evBoxOk 26 ⟨165, 169, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_21 :
    m9t07s_03ba_evBoxOk 26 ⟨169, 173, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_22 :
    m9t07s_03ba_evBoxOk 26 ⟨173, 177, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_23 :
    m9t07s_03ba_evBoxOk 26 ⟨177, 181, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_24 :
    m9t07s_03ba_evBoxOk 26 ⟨181, 185, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_25 :
    m9t07s_03ba_evBoxOk 26 ⟨370, 377, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev26_26 :
    m9t07s_03ba_evBoxOk 26 ⟨377, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07s_03ba_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_m11 m9t07s_03ba_m12 m9t07s_03ba_m22
      m9t07s_03ba_m11Col m9t07s_03ba_m12Col m9t07s_03ba_m22Col
      m9t07s_03ba_hsI m9t07s_03ba_hσI m9t07s_03ba_heI
      26 48 1 27 1 m9t07s_03ba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev26_26 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07s_03ba_ev28_0 :
    m9t07s_03ba_evBoxOk 28 ⟨58, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_1 :
    m9t07s_03ba_evBoxOk 28 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_2 :
    m9t07s_03ba_evBoxOk 28 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_3 :
    m9t07s_03ba_evBoxOk 28 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_4 :
    m9t07s_03ba_evBoxOk 28 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_5 :
    m9t07s_03ba_evBoxOk 28 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_6 :
    m9t07s_03ba_evBoxOk 28 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_7 :
    m9t07s_03ba_evBoxOk 28 ⟨65, 67, 2, 8, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_8 :
    m9t07s_03ba_evBoxOk 28 ⟨67, 69, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_9 :
    m9t07s_03ba_evBoxOk 28 ⟨69, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_10 :
    m9t07s_03ba_evBoxOk 28 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_11 :
    m9t07s_03ba_evBoxOk 28 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_12 :
    m9t07s_03ba_evBoxOk 28 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_13 :
    m9t07s_03ba_evBoxOk 28 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_14 :
    m9t07s_03ba_evBoxOk 28 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_15 :
    m9t07s_03ba_evBoxOk 28 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_16 :
    m9t07s_03ba_evBoxOk 28 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_17 :
    m9t07s_03ba_evBoxOk 28 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_18 :
    m9t07s_03ba_evBoxOk 28 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_19 :
    m9t07s_03ba_evBoxOk 28 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_20 :
    m9t07s_03ba_evBoxOk 28 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_21 :
    m9t07s_03ba_evBoxOk 28 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev28_22 :
    m9t07s_03ba_evBoxOk 28 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07s_03ba_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_m11 m9t07s_03ba_m12 m9t07s_03ba_m22
      m9t07s_03ba_m11Col m9t07s_03ba_m12Col m9t07s_03ba_m22Col
      m9t07s_03ba_hsI m9t07s_03ba_hσI m9t07s_03ba_heI
      28 48 1 29 1 m9t07s_03ba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev28_22 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
