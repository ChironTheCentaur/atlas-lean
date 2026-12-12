/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbaCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5060, 0.5090] x [1.134375, 1.1421875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3HiB01bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB01bba_ev2_0 :
    lm3HiB01bba_evBoxOk 2 ⟨48, 49, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_1 :
    lm3HiB01bba_evBoxOk 2 ⟨49, 50, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_2 :
    lm3HiB01bba_evBoxOk 2 ⟨50, 51, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_3 :
    lm3HiB01bba_evBoxOk 2 ⟨51, 52, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_4 :
    lm3HiB01bba_evBoxOk 2 ⟨52, 53, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_5 :
    lm3HiB01bba_evBoxOk 2 ⟨53, 54, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_6 :
    lm3HiB01bba_evBoxOk 2 ⟨54, 55, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_7 :
    lm3HiB01bba_evBoxOk 2 ⟨55, 57, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_8 :
    lm3HiB01bba_evBoxOk 2 ⟨57, 59, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_9 :
    lm3HiB01bba_evBoxOk 2 ⟨59, 61, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_10 :
    lm3HiB01bba_evBoxOk 2 ⟨61, 63, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_11 :
    lm3HiB01bba_evBoxOk 2 ⟨63, 65, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_12 :
    lm3HiB01bba_evBoxOk 2 ⟨65, 67, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_13 :
    lm3HiB01bba_evBoxOk 2 ⟨67, 69, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_14 :
    lm3HiB01bba_evBoxOk 2 ⟨69, 71, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_15 :
    lm3HiB01bba_evBoxOk 2 ⟨71, 73, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_16 :
    lm3HiB01bba_evBoxOk 2 ⟨73, 75, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_17 :
    lm3HiB01bba_evBoxOk 2 ⟨75, 77, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_18 :
    lm3HiB01bba_evBoxOk 2 ⟨77, 79, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_19 :
    lm3HiB01bba_evBoxOk 2 ⟨79, 80, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_20 :
    lm3HiB01bba_evBoxOk 2 ⟨80, 81, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_21 :
    lm3HiB01bba_evBoxOk 2 ⟨81, 82, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_22 :
    lm3HiB01bba_evBoxOk 2 ⟨82, 83, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_23 :
    lm3HiB01bba_evBoxOk 2 ⟨83, 84, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_24 :
    lm3HiB01bba_evBoxOk 2 ⟨84, 85, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_25 :
    lm3HiB01bba_evBoxOk 2 ⟨85, 86, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_26 :
    lm3HiB01bba_evBoxOk 2 ⟨86, 87, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_27 :
    lm3HiB01bba_evBoxOk 2 ⟨87, 88, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_28 :
    lm3HiB01bba_evBoxOk 2 ⟨44, 45, 8, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_29 :
    lm3HiB01bba_evBoxOk 2 ⟨45, 46, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_30 :
    lm3HiB01bba_evBoxOk 2 ⟨46, 47, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_31 :
    lm3HiB01bba_evBoxOk 2 ⟨47, 48, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_32 :
    lm3HiB01bba_evBoxOk 2 ⟨48, 49, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_33 :
    lm3HiB01bba_evBoxOk 2 ⟨49, 50, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_34 :
    lm3HiB01bba_evBoxOk 2 ⟨50, 51, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_35 :
    lm3HiB01bba_evBoxOk 2 ⟨51, 53, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_36 :
    lm3HiB01bba_evBoxOk 2 ⟨53, 55, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_37 :
    lm3HiB01bba_evBoxOk 2 ⟨55, 57, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_38 :
    lm3HiB01bba_evBoxOk 2 ⟨57, 59, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_39 :
    lm3HiB01bba_evBoxOk 2 ⟨59, 61, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_40 :
    lm3HiB01bba_evBoxOk 2 ⟨61, 63, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_41 :
    lm3HiB01bba_evBoxOk 2 ⟨63, 65, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_42 :
    lm3HiB01bba_evBoxOk 2 ⟨65, 69, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_43 :
    lm3HiB01bba_evBoxOk 2 ⟨69, 73, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_44 :
    lm3HiB01bba_evBoxOk 2 ⟨73, 77, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_45 :
    lm3HiB01bba_evBoxOk 2 ⟨77, 81, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_46 :
    lm3HiB01bba_evBoxOk 2 ⟨81, 85, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_47 :
    lm3HiB01bba_evBoxOk 2 ⟨85, 89, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_48 :
    lm3HiB01bba_evBoxOk 2 ⟨89, 93, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_49 :
    lm3HiB01bba_evBoxOk 2 ⟨93, 101, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_50 :
    lm3HiB01bba_evBoxOk 2 ⟨101, 109, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_51 :
    lm3HiB01bba_evBoxOk 2 ⟨109, 117, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_52 :
    lm3HiB01bba_evBoxOk 2 ⟨117, 125, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_53 :
    lm3HiB01bba_evBoxOk 2 ⟨125, 133, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_54 :
    lm3HiB01bba_evBoxOk 2 ⟨133, 141, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_55 :
    lm3HiB01bba_evBoxOk 2 ⟨141, 149, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_56 :
    lm3HiB01bba_evBoxOk 2 ⟨149, 157, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_57 :
    lm3HiB01bba_evBoxOk 2 ⟨157, 173, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_58 :
    lm3HiB01bba_evBoxOk 2 ⟨173, 189, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_59 :
    lm3HiB01bba_evBoxOk 2 ⟨189, 205, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_60 :
    lm3HiB01bba_evBoxOk 2 ⟨205, 221, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_61 :
    lm3HiB01bba_evBoxOk 2 ⟨221, 237, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev2_62 :
    lm3HiB01bba_evBoxOk 2 ⟨237, 256, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB01bba_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bba_m11 lm3HiB01bba_m12 lm3HiB01bba_m22
      lm3HiB01bba_m11Col lm3HiB01bba_m12Col lm3HiB01bba_m22Col
      lm3HiB01bba_hsI lm3HiB01bba_hσI lm3HiB01bba_heI
      2 32 1 3 1 lm3HiB01bba_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev2_62 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
