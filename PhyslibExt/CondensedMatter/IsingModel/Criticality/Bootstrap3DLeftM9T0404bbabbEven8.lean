/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbabbCore

/-!
# Mixed Even Chunk 8 for `[0.516875,0.517]x[1.390125,1.39025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..20]` for `m9t04_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbabb_ev16_0 :
    m9t04_04bbabb_evBoxOk 16 ⟨136, 137, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_1 :
    m9t04_04bbabb_evBoxOk 16 ⟨137, 138, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_2 :
    m9t04_04bbabb_evBoxOk 16 ⟨69, 70, 4, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_3 :
    m9t04_04bbabb_evBoxOk 16 ⟨70, 71, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_4 :
    m9t04_04bbabb_evBoxOk 16 ⟨71, 72, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_5 :
    m9t04_04bbabb_evBoxOk 16 ⟨72, 73, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_6 :
    m9t04_04bbabb_evBoxOk 16 ⟨73, 74, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_7 :
    m9t04_04bbabb_evBoxOk 16 ⟨74, 75, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_8 :
    m9t04_04bbabb_evBoxOk 16 ⟨75, 76, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_9 :
    m9t04_04bbabb_evBoxOk 16 ⟨76, 77, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_10 :
    m9t04_04bbabb_evBoxOk 16 ⟨77, 78, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_11 :
    m9t04_04bbabb_evBoxOk 16 ⟨78, 79, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_12 :
    m9t04_04bbabb_evBoxOk 16 ⟨79, 80, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_13 :
    m9t04_04bbabb_evBoxOk 16 ⟨80, 81, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_14 :
    m9t04_04bbabb_evBoxOk 16 ⟨81, 82, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_15 :
    m9t04_04bbabb_evBoxOk 16 ⟨41, 42, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_16 :
    m9t04_04bbabb_evBoxOk 16 ⟨42, 43, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_17 :
    m9t04_04bbabb_evBoxOk 16 ⟨43, 44, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_18 :
    m9t04_04bbabb_evBoxOk 16 ⟨44, 45, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_19 :
    m9t04_04bbabb_evBoxOk 16 ⟨45, 46, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_20 :
    m9t04_04bbabb_evBoxOk 16 ⟨46, 47, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_21 :
    m9t04_04bbabb_evBoxOk 16 ⟨47, 48, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_22 :
    m9t04_04bbabb_evBoxOk 16 ⟨48, 49, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_23 :
    m9t04_04bbabb_evBoxOk 16 ⟨49, 50, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_24 :
    m9t04_04bbabb_evBoxOk 16 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_25 :
    m9t04_04bbabb_evBoxOk 16 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_26 :
    m9t04_04bbabb_evBoxOk 16 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_27 :
    m9t04_04bbabb_evBoxOk 16 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_28 :
    m9t04_04bbabb_evBoxOk 16 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_29 :
    m9t04_04bbabb_evBoxOk 16 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_30 :
    m9t04_04bbabb_evBoxOk 16 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_31 :
    m9t04_04bbabb_evBoxOk 16 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_32 :
    m9t04_04bbabb_evBoxOk 16 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_33 :
    m9t04_04bbabb_evBoxOk 16 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_34 :
    m9t04_04bbabb_evBoxOk 16 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_35 :
    m9t04_04bbabb_evBoxOk 16 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_36 :
    m9t04_04bbabb_evBoxOk 16 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_37 :
    m9t04_04bbabb_evBoxOk 16 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_38 :
    m9t04_04bbabb_evBoxOk 16 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_39 :
    m9t04_04bbabb_evBoxOk 16 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_40 :
    m9t04_04bbabb_evBoxOk 16 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_41 :
    m9t04_04bbabb_evBoxOk 16 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_42 :
    m9t04_04bbabb_evBoxOk 16 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_43 :
    m9t04_04bbabb_evBoxOk 16 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_44 :
    m9t04_04bbabb_evBoxOk 16 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_45 :
    m9t04_04bbabb_evBoxOk 16 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_46 :
    m9t04_04bbabb_evBoxOk 16 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_47 :
    m9t04_04bbabb_evBoxOk 16 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_48 :
    m9t04_04bbabb_evBoxOk 16 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_49 :
    m9t04_04bbabb_evBoxOk 16 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_50 :
    m9t04_04bbabb_evBoxOk 16 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_51 :
    m9t04_04bbabb_evBoxOk 16 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_52 :
    m9t04_04bbabb_evBoxOk 16 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_53 :
    m9t04_04bbabb_evBoxOk 16 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_54 :
    m9t04_04bbabb_evBoxOk 16 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_55 :
    m9t04_04bbabb_evBoxOk 16 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_56 :
    m9t04_04bbabb_evBoxOk 16 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_57 :
    m9t04_04bbabb_evBoxOk 16 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_58 :
    m9t04_04bbabb_evBoxOk 16 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_59 :
    m9t04_04bbabb_evBoxOk 16 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_60 :
    m9t04_04bbabb_evBoxOk 16 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev16_61 :
    m9t04_04bbabb_evBoxOk 16 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t04_04bbabb_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_m11 m9t04_04bbabb_m12 m9t04_04bbabb_m22
      m9t04_04bbabb_m11Col m9t04_04bbabb_m12Col m9t04_04bbabb_m22Col
      m9t04_04bbabb_hsI m9t04_04bbabb_hσI m9t04_04bbabb_heI
      16 48 1 17 1 m9t04_04bbabb_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev16_61 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t04_04bbabb_ev18_0 :
    m9t04_04bbabb_evBoxOk 18 ⟨76, 77, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_1 :
    m9t04_04bbabb_evBoxOk 18 ⟨77, 78, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_2 :
    m9t04_04bbabb_evBoxOk 18 ⟨78, 79, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_3 :
    m9t04_04bbabb_evBoxOk 18 ⟨79, 80, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_4 :
    m9t04_04bbabb_evBoxOk 18 ⟨80, 81, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_5 :
    m9t04_04bbabb_evBoxOk 18 ⟨81, 82, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_6 :
    m9t04_04bbabb_evBoxOk 18 ⟨82, 83, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_7 :
    m9t04_04bbabb_evBoxOk 18 ⟨83, 84, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_8 :
    m9t04_04bbabb_evBoxOk 18 ⟨42, 43, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_9 :
    m9t04_04bbabb_evBoxOk 18 ⟨43, 44, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_10 :
    m9t04_04bbabb_evBoxOk 18 ⟨44, 45, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_11 :
    m9t04_04bbabb_evBoxOk 18 ⟨45, 46, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_12 :
    m9t04_04bbabb_evBoxOk 18 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_13 :
    m9t04_04bbabb_evBoxOk 18 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_14 :
    m9t04_04bbabb_evBoxOk 18 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_15 :
    m9t04_04bbabb_evBoxOk 18 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_16 :
    m9t04_04bbabb_evBoxOk 18 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_17 :
    m9t04_04bbabb_evBoxOk 18 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_18 :
    m9t04_04bbabb_evBoxOk 18 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_19 :
    m9t04_04bbabb_evBoxOk 18 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_20 :
    m9t04_04bbabb_evBoxOk 18 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_21 :
    m9t04_04bbabb_evBoxOk 18 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_22 :
    m9t04_04bbabb_evBoxOk 18 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_23 :
    m9t04_04bbabb_evBoxOk 18 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_24 :
    m9t04_04bbabb_evBoxOk 18 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_25 :
    m9t04_04bbabb_evBoxOk 18 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_26 :
    m9t04_04bbabb_evBoxOk 18 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_27 :
    m9t04_04bbabb_evBoxOk 18 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_28 :
    m9t04_04bbabb_evBoxOk 18 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_29 :
    m9t04_04bbabb_evBoxOk 18 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_30 :
    m9t04_04bbabb_evBoxOk 18 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_31 :
    m9t04_04bbabb_evBoxOk 18 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_32 :
    m9t04_04bbabb_evBoxOk 18 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_33 :
    m9t04_04bbabb_evBoxOk 18 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_34 :
    m9t04_04bbabb_evBoxOk 18 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_35 :
    m9t04_04bbabb_evBoxOk 18 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_36 :
    m9t04_04bbabb_evBoxOk 18 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_37 :
    m9t04_04bbabb_evBoxOk 18 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_38 :
    m9t04_04bbabb_evBoxOk 18 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_39 :
    m9t04_04bbabb_evBoxOk 18 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_40 :
    m9t04_04bbabb_evBoxOk 18 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_41 :
    m9t04_04bbabb_evBoxOk 18 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_42 :
    m9t04_04bbabb_evBoxOk 18 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_43 :
    m9t04_04bbabb_evBoxOk 18 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_44 :
    m9t04_04bbabb_evBoxOk 18 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_45 :
    m9t04_04bbabb_evBoxOk 18 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_46 :
    m9t04_04bbabb_evBoxOk 18 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_47 :
    m9t04_04bbabb_evBoxOk 18 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_48 :
    m9t04_04bbabb_evBoxOk 18 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_49 :
    m9t04_04bbabb_evBoxOk 18 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_50 :
    m9t04_04bbabb_evBoxOk 18 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_51 :
    m9t04_04bbabb_evBoxOk 18 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_52 :
    m9t04_04bbabb_evBoxOk 18 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_53 :
    m9t04_04bbabb_evBoxOk 18 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_54 :
    m9t04_04bbabb_evBoxOk 18 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev18_55 :
    m9t04_04bbabb_evBoxOk 18 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t04_04bbabb_ev18_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_m11 m9t04_04bbabb_m12 m9t04_04bbabb_m22
      m9t04_04bbabb_m11Col m9t04_04bbabb_m12Col m9t04_04bbabb_m22Col
      m9t04_04bbabb_hsI m9t04_04bbabb_hσI m9t04_04bbabb_heI
      18 48 1 19 1 m9t04_04bbabb_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev18_55 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t04_04bbabb_ev20_0 :
    m9t04_04bbabb_evBoxOk 20 ⟨84, 85, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_1 :
    m9t04_04bbabb_evBoxOk 20 ⟨85, 86, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_2 :
    m9t04_04bbabb_evBoxOk 20 ⟨86, 87, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_3 :
    m9t04_04bbabb_evBoxOk 20 ⟨87, 88, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_4 :
    m9t04_04bbabb_evBoxOk 20 ⟨44, 45, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_5 :
    m9t04_04bbabb_evBoxOk 20 ⟨45, 46, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_6 :
    m9t04_04bbabb_evBoxOk 20 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_7 :
    m9t04_04bbabb_evBoxOk 20 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_8 :
    m9t04_04bbabb_evBoxOk 20 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_9 :
    m9t04_04bbabb_evBoxOk 20 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_10 :
    m9t04_04bbabb_evBoxOk 20 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_11 :
    m9t04_04bbabb_evBoxOk 20 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_12 :
    m9t04_04bbabb_evBoxOk 20 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_13 :
    m9t04_04bbabb_evBoxOk 20 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_14 :
    m9t04_04bbabb_evBoxOk 20 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_15 :
    m9t04_04bbabb_evBoxOk 20 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_16 :
    m9t04_04bbabb_evBoxOk 20 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_17 :
    m9t04_04bbabb_evBoxOk 20 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_18 :
    m9t04_04bbabb_evBoxOk 20 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_19 :
    m9t04_04bbabb_evBoxOk 20 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_20 :
    m9t04_04bbabb_evBoxOk 20 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_21 :
    m9t04_04bbabb_evBoxOk 20 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_22 :
    m9t04_04bbabb_evBoxOk 20 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_23 :
    m9t04_04bbabb_evBoxOk 20 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_24 :
    m9t04_04bbabb_evBoxOk 20 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_25 :
    m9t04_04bbabb_evBoxOk 20 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_26 :
    m9t04_04bbabb_evBoxOk 20 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_27 :
    m9t04_04bbabb_evBoxOk 20 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_28 :
    m9t04_04bbabb_evBoxOk 20 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_29 :
    m9t04_04bbabb_evBoxOk 20 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_30 :
    m9t04_04bbabb_evBoxOk 20 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_31 :
    m9t04_04bbabb_evBoxOk 20 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_32 :
    m9t04_04bbabb_evBoxOk 20 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_33 :
    m9t04_04bbabb_evBoxOk 20 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_34 :
    m9t04_04bbabb_evBoxOk 20 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_35 :
    m9t04_04bbabb_evBoxOk 20 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_36 :
    m9t04_04bbabb_evBoxOk 20 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_37 :
    m9t04_04bbabb_evBoxOk 20 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_38 :
    m9t04_04bbabb_evBoxOk 20 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_39 :
    m9t04_04bbabb_evBoxOk 20 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_40 :
    m9t04_04bbabb_evBoxOk 20 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_41 :
    m9t04_04bbabb_evBoxOk 20 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_42 :
    m9t04_04bbabb_evBoxOk 20 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_43 :
    m9t04_04bbabb_evBoxOk 20 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_44 :
    m9t04_04bbabb_evBoxOk 20 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_45 :
    m9t04_04bbabb_evBoxOk 20 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_46 :
    m9t04_04bbabb_evBoxOk 20 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_47 :
    m9t04_04bbabb_evBoxOk 20 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_48 :
    m9t04_04bbabb_evBoxOk 20 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_49 :
    m9t04_04bbabb_evBoxOk 20 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_50 :
    m9t04_04bbabb_evBoxOk 20 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_ev20_51 :
    m9t04_04bbabb_evBoxOk 20 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t04_04bbabb_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_m11 m9t04_04bbabb_m12 m9t04_04bbabb_m22
      m9t04_04bbabb_m11Col m9t04_04bbabb_m12Col m9t04_04bbabb_m22Col
      m9t04_04bbabb_hsI m9t04_04bbabb_hσI m9t04_04bbabb_heI
      20 48 1 21 1 m9t04_04bbabb_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_ev20_51 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
