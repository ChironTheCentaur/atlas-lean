/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03baCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5000, 0.5030] x [1.0675, 1.0788]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm1Hi03ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi03ba_ev4_0 :
    lm1Hi03ba_evBoxOk 4 ⟨80, 81, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_1 :
    lm1Hi03ba_evBoxOk 4 ⟨81, 82, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_2 :
    lm1Hi03ba_evBoxOk 4 ⟨82, 83, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_3 :
    lm1Hi03ba_evBoxOk 4 ⟨83, 84, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_4 :
    lm1Hi03ba_evBoxOk 4 ⟨42, 43, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_5 :
    lm1Hi03ba_evBoxOk 4 ⟨43, 44, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_6 :
    lm1Hi03ba_evBoxOk 4 ⟨44, 45, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_7 :
    lm1Hi03ba_evBoxOk 4 ⟨45, 46, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_8 :
    lm1Hi03ba_evBoxOk 4 ⟨46, 47, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_9 :
    lm1Hi03ba_evBoxOk 4 ⟨47, 48, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_10 :
    lm1Hi03ba_evBoxOk 4 ⟨48, 49, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_11 :
    lm1Hi03ba_evBoxOk 4 ⟨49, 50, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_12 :
    lm1Hi03ba_evBoxOk 4 ⟨50, 51, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_13 :
    lm1Hi03ba_evBoxOk 4 ⟨51, 52, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_14 :
    lm1Hi03ba_evBoxOk 4 ⟨52, 53, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_15 :
    lm1Hi03ba_evBoxOk 4 ⟨53, 54, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_16 :
    lm1Hi03ba_evBoxOk 4 ⟨54, 55, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_17 :
    lm1Hi03ba_evBoxOk 4 ⟨55, 56, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_18 :
    lm1Hi03ba_evBoxOk 4 ⟨56, 57, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_19 :
    lm1Hi03ba_evBoxOk 4 ⟨57, 58, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_20 :
    lm1Hi03ba_evBoxOk 4 ⟨58, 59, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_21 :
    lm1Hi03ba_evBoxOk 4 ⟨59, 60, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_22 :
    lm1Hi03ba_evBoxOk 4 ⟨60, 61, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_23 :
    lm1Hi03ba_evBoxOk 4 ⟨61, 62, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_24 :
    lm1Hi03ba_evBoxOk 4 ⟨62, 63, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_25 :
    lm1Hi03ba_evBoxOk 4 ⟨63, 64, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_26 :
    lm1Hi03ba_evBoxOk 4 ⟨64, 65, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_27 :
    lm1Hi03ba_evBoxOk 4 ⟨65, 67, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_28 :
    lm1Hi03ba_evBoxOk 4 ⟨67, 69, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_29 :
    lm1Hi03ba_evBoxOk 4 ⟨69, 71, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_30 :
    lm1Hi03ba_evBoxOk 4 ⟨71, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_31 :
    lm1Hi03ba_evBoxOk 4 ⟨73, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_32 :
    lm1Hi03ba_evBoxOk 4 ⟨75, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_33 :
    lm1Hi03ba_evBoxOk 4 ⟨77, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_34 :
    lm1Hi03ba_evBoxOk 4 ⟨79, 81, 8, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_35 :
    lm1Hi03ba_evBoxOk 4 ⟨81, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_36 :
    lm1Hi03ba_evBoxOk 4 ⟨85, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_37 :
    lm1Hi03ba_evBoxOk 4 ⟨89, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_38 :
    lm1Hi03ba_evBoxOk 4 ⟨93, 97, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_39 :
    lm1Hi03ba_evBoxOk 4 ⟨97, 101, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_40 :
    lm1Hi03ba_evBoxOk 4 ⟨101, 105, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_41 :
    lm1Hi03ba_evBoxOk 4 ⟨105, 109, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_42 :
    lm1Hi03ba_evBoxOk 4 ⟨109, 113, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_43 :
    lm1Hi03ba_evBoxOk 4 ⟨113, 121, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_44 :
    lm1Hi03ba_evBoxOk 4 ⟨121, 129, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_45 :
    lm1Hi03ba_evBoxOk 4 ⟨129, 137, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_46 :
    lm1Hi03ba_evBoxOk 4 ⟨137, 145, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_47 :
    lm1Hi03ba_evBoxOk 4 ⟨145, 153, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_48 :
    lm1Hi03ba_evBoxOk 4 ⟨153, 161, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_49 :
    lm1Hi03ba_evBoxOk 4 ⟨161, 169, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_50 :
    lm1Hi03ba_evBoxOk 4 ⟨169, 177, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_51 :
    lm1Hi03ba_evBoxOk 4 ⟨177, 185, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_52 :
    lm1Hi03ba_evBoxOk 4 ⟨185, 201, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_53 :
    lm1Hi03ba_evBoxOk 4 ⟨201, 217, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_54 :
    lm1Hi03ba_evBoxOk 4 ⟨217, 233, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_55 :
    lm1Hi03ba_evBoxOk 4 ⟨233, 249, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_56 :
    lm1Hi03ba_evBoxOk 4 ⟨249, 265, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_57 :
    lm1Hi03ba_evBoxOk 4 ⟨265, 281, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_58 :
    lm1Hi03ba_evBoxOk 4 ⟨281, 297, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03ba_ev4_59 :
    lm1Hi03ba_evBoxOk 4 ⟨297, 320, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi03ba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03ba_m11 lm1Hi03ba_m12 lm1Hi03ba_m22
      lm1Hi03ba_m11Col lm1Hi03ba_m12Col lm1Hi03ba_m22Col
      lm1Hi03ba_hsI lm1Hi03ba_hσI lm1Hi03ba_heI
      4 40 1 5 1 lm1Hi03ba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03ba_ev4_59 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
