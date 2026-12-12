/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03baCore

/-!
# Mixed Even Chunk 8 for `[0.51675,0.516875]x[1.39775,1.398]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..18]` for `m9t07s_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03ba_ev16_0 :
    m9t07s_03ba_evBoxOk 16 ⟨136, 137, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_1 :
    m9t07s_03ba_evBoxOk 16 ⟨137, 138, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_2 :
    m9t07s_03ba_evBoxOk 16 ⟨138, 139, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_3 :
    m9t07s_03ba_evBoxOk 16 ⟨139, 140, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_4 :
    m9t07s_03ba_evBoxOk 16 ⟨70, 71, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_5 :
    m9t07s_03ba_evBoxOk 16 ⟨71, 72, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_6 :
    m9t07s_03ba_evBoxOk 16 ⟨72, 73, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_7 :
    m9t07s_03ba_evBoxOk 16 ⟨73, 74, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_8 :
    m9t07s_03ba_evBoxOk 16 ⟨74, 75, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_9 :
    m9t07s_03ba_evBoxOk 16 ⟨75, 76, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_10 :
    m9t07s_03ba_evBoxOk 16 ⟨76, 77, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_11 :
    m9t07s_03ba_evBoxOk 16 ⟨77, 78, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_12 :
    m9t07s_03ba_evBoxOk 16 ⟨78, 79, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_13 :
    m9t07s_03ba_evBoxOk 16 ⟨79, 80, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_14 :
    m9t07s_03ba_evBoxOk 16 ⟨80, 81, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_15 :
    m9t07s_03ba_evBoxOk 16 ⟨81, 82, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_16 :
    m9t07s_03ba_evBoxOk 16 ⟨41, 42, 2, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_17 :
    m9t07s_03ba_evBoxOk 16 ⟨42, 43, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_18 :
    m9t07s_03ba_evBoxOk 16 ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_19 :
    m9t07s_03ba_evBoxOk 16 ⟨44, 45, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_20 :
    m9t07s_03ba_evBoxOk 16 ⟨45, 46, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_21 :
    m9t07s_03ba_evBoxOk 16 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_22 :
    m9t07s_03ba_evBoxOk 16 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_23 :
    m9t07s_03ba_evBoxOk 16 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_24 :
    m9t07s_03ba_evBoxOk 16 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_25 :
    m9t07s_03ba_evBoxOk 16 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_26 :
    m9t07s_03ba_evBoxOk 16 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_27 :
    m9t07s_03ba_evBoxOk 16 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_28 :
    m9t07s_03ba_evBoxOk 16 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_29 :
    m9t07s_03ba_evBoxOk 16 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_30 :
    m9t07s_03ba_evBoxOk 16 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_31 :
    m9t07s_03ba_evBoxOk 16 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_32 :
    m9t07s_03ba_evBoxOk 16 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_33 :
    m9t07s_03ba_evBoxOk 16 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_34 :
    m9t07s_03ba_evBoxOk 16 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_35 :
    m9t07s_03ba_evBoxOk 16 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_36 :
    m9t07s_03ba_evBoxOk 16 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_37 :
    m9t07s_03ba_evBoxOk 16 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_38 :
    m9t07s_03ba_evBoxOk 16 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_39 :
    m9t07s_03ba_evBoxOk 16 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_40 :
    m9t07s_03ba_evBoxOk 16 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_41 :
    m9t07s_03ba_evBoxOk 16 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_42 :
    m9t07s_03ba_evBoxOk 16 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_43 :
    m9t07s_03ba_evBoxOk 16 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_44 :
    m9t07s_03ba_evBoxOk 16 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_45 :
    m9t07s_03ba_evBoxOk 16 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_46 :
    m9t07s_03ba_evBoxOk 16 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_47 :
    m9t07s_03ba_evBoxOk 16 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_48 :
    m9t07s_03ba_evBoxOk 16 ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_49 :
    m9t07s_03ba_evBoxOk 16 ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_50 :
    m9t07s_03ba_evBoxOk 16 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_51 :
    m9t07s_03ba_evBoxOk 16 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_52 :
    m9t07s_03ba_evBoxOk 16 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_53 :
    m9t07s_03ba_evBoxOk 16 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_54 :
    m9t07s_03ba_evBoxOk 16 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_55 :
    m9t07s_03ba_evBoxOk 16 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_56 :
    m9t07s_03ba_evBoxOk 16 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_57 :
    m9t07s_03ba_evBoxOk 16 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev16_58 :
    m9t07s_03ba_evBoxOk 16 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07s_03ba_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_m11 m9t07s_03ba_m12 m9t07s_03ba_m22
      m9t07s_03ba_m11Col m9t07s_03ba_m12Col m9t07s_03ba_m22Col
      m9t07s_03ba_hsI m9t07s_03ba_hσI m9t07s_03ba_heI
      16 48 1 17 1 m9t07s_03ba_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev16_58 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07s_03ba_ev18_0 :
    m9t07s_03ba_evBoxOk 18 ⟨152, 153, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_1 :
    m9t07s_03ba_evBoxOk 18 ⟨153, 155, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_2 :
    m9t07s_03ba_evBoxOk 18 ⟨155, 157, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_3 :
    m9t07s_03ba_evBoxOk 18 ⟨157, 159, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_4 :
    m9t07s_03ba_evBoxOk 18 ⟨159, 161, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_5 :
    m9t07s_03ba_evBoxOk 18 ⟨161, 163, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_6 :
    m9t07s_03ba_evBoxOk 18 ⟨163, 165, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_7 :
    m9t07s_03ba_evBoxOk 18 ⟨165, 167, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_8 :
    m9t07s_03ba_evBoxOk 18 ⟨167, 169, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_9 :
    m9t07s_03ba_evBoxOk 18 ⟨169, 171, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_10 :
    m9t07s_03ba_evBoxOk 18 ⟨171, 175, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_11 :
    m9t07s_03ba_evBoxOk 18 ⟨175, 179, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_12 :
    m9t07s_03ba_evBoxOk 18 ⟨179, 183, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_13 :
    m9t07s_03ba_evBoxOk 18 ⟨183, 187, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_14 :
    m9t07s_03ba_evBoxOk 18 ⟨187, 191, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_15 :
    m9t07s_03ba_evBoxOk 18 ⟨191, 195, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_16 :
    m9t07s_03ba_evBoxOk 18 ⟨195, 199, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_17 :
    m9t07s_03ba_evBoxOk 18 ⟨199, 203, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_18 :
    m9t07s_03ba_evBoxOk 18 ⟨203, 207, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_19 :
    m9t07s_03ba_evBoxOk 18 ⟨207, 211, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_20 :
    m9t07s_03ba_evBoxOk 18 ⟨211, 215, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_21 :
    m9t07s_03ba_evBoxOk 18 ⟨215, 219, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_22 :
    m9t07s_03ba_evBoxOk 18 ⟨219, 223, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_23 :
    m9t07s_03ba_evBoxOk 18 ⟨223, 227, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_24 :
    m9t07s_03ba_evBoxOk 18 ⟨227, 231, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_25 :
    m9t07s_03ba_evBoxOk 18 ⟨231, 235, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_26 :
    m9t07s_03ba_evBoxOk 18 ⟨235, 239, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_27 :
    m9t07s_03ba_evBoxOk 18 ⟨239, 243, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_28 :
    m9t07s_03ba_evBoxOk 18 ⟨243, 247, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_29 :
    m9t07s_03ba_evBoxOk 18 ⟨247, 251, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_30 :
    m9t07s_03ba_evBoxOk 18 ⟨251, 255, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_31 :
    m9t07s_03ba_evBoxOk 18 ⟨255, 259, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_32 :
    m9t07s_03ba_evBoxOk 18 ⟨259, 263, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_33 :
    m9t07s_03ba_evBoxOk 18 ⟨263, 267, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_34 :
    m9t07s_03ba_evBoxOk 18 ⟨267, 271, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_35 :
    m9t07s_03ba_evBoxOk 18 ⟨271, 275, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_36 :
    m9t07s_03ba_evBoxOk 18 ⟨275, 279, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_37 :
    m9t07s_03ba_evBoxOk 18 ⟨279, 283, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_38 :
    m9t07s_03ba_evBoxOk 18 ⟨283, 287, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_39 :
    m9t07s_03ba_evBoxOk 18 ⟨287, 291, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_40 :
    m9t07s_03ba_evBoxOk 18 ⟨291, 295, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_41 :
    m9t07s_03ba_evBoxOk 18 ⟨295, 299, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_42 :
    m9t07s_03ba_evBoxOk 18 ⟨299, 307, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_43 :
    m9t07s_03ba_evBoxOk 18 ⟨307, 315, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_44 :
    m9t07s_03ba_evBoxOk 18 ⟨315, 323, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_45 :
    m9t07s_03ba_evBoxOk 18 ⟨323, 331, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_46 :
    m9t07s_03ba_evBoxOk 18 ⟨331, 339, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_47 :
    m9t07s_03ba_evBoxOk 18 ⟨339, 347, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_48 :
    m9t07s_03ba_evBoxOk 18 ⟨347, 355, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_49 :
    m9t07s_03ba_evBoxOk 18 ⟨355, 363, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_50 :
    m9t07s_03ba_evBoxOk 18 ⟨363, 371, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_51 :
    m9t07s_03ba_evBoxOk 18 ⟨742, 755, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_ev18_52 :
    m9t07s_03ba_evBoxOk 18 ⟨755, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07s_03ba_ev18_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_m11 m9t07s_03ba_m12 m9t07s_03ba_m22
      m9t07s_03ba_m11Col m9t07s_03ba_m12Col m9t07s_03ba_m22Col
      m9t07s_03ba_hsI m9t07s_03ba_hσI m9t07s_03ba_heI
      18 48 1 19 1 m9t07s_03ba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_ev18_52 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
