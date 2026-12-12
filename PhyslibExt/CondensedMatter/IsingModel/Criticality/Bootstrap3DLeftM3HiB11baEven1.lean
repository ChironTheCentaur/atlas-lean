/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5090, 0.5120] x [1.11875, 1.134375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3HiB11ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11ba_ev2_0 :
    lm3HiB11ba_evBoxOk 2 ⟨48, 49, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_1 :
    lm3HiB11ba_evBoxOk 2 ⟨49, 50, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_2 :
    lm3HiB11ba_evBoxOk 2 ⟨50, 51, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_3 :
    lm3HiB11ba_evBoxOk 2 ⟨51, 52, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_4 :
    lm3HiB11ba_evBoxOk 2 ⟨52, 53, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_5 :
    lm3HiB11ba_evBoxOk 2 ⟨53, 55, 16, 15, 6, 2⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_6 :
    lm3HiB11ba_evBoxOk 2 ⟨55, 57, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_7 :
    lm3HiB11ba_evBoxOk 2 ⟨57, 59, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_8 :
    lm3HiB11ba_evBoxOk 2 ⟨59, 61, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_9 :
    lm3HiB11ba_evBoxOk 2 ⟨61, 63, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_10 :
    lm3HiB11ba_evBoxOk 2 ⟨63, 65, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_11 :
    lm3HiB11ba_evBoxOk 2 ⟨65, 67, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_12 :
    lm3HiB11ba_evBoxOk 2 ⟨67, 69, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_13 :
    lm3HiB11ba_evBoxOk 2 ⟨69, 71, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_14 :
    lm3HiB11ba_evBoxOk 2 ⟨71, 73, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_15 :
    lm3HiB11ba_evBoxOk 2 ⟨73, 75, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_16 :
    lm3HiB11ba_evBoxOk 2 ⟨75, 77, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_17 :
    lm3HiB11ba_evBoxOk 2 ⟨77, 79, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_18 :
    lm3HiB11ba_evBoxOk 2 ⟨79, 81, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_19 :
    lm3HiB11ba_evBoxOk 2 ⟨81, 82, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_20 :
    lm3HiB11ba_evBoxOk 2 ⟨82, 83, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_21 :
    lm3HiB11ba_evBoxOk 2 ⟨83, 84, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_22 :
    lm3HiB11ba_evBoxOk 2 ⟨84, 85, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_23 :
    lm3HiB11ba_evBoxOk 2 ⟨85, 87, 16, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_24 :
    lm3HiB11ba_evBoxOk 2 ⟨87, 89, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_25 :
    lm3HiB11ba_evBoxOk 2 ⟨89, 91, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_26 :
    lm3HiB11ba_evBoxOk 2 ⟨91, 93, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_27 :
    lm3HiB11ba_evBoxOk 2 ⟨93, 95, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_28 :
    lm3HiB11ba_evBoxOk 2 ⟨95, 97, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_29 :
    lm3HiB11ba_evBoxOk 2 ⟨97, 99, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_30 :
    lm3HiB11ba_evBoxOk 2 ⟨99, 101, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_31 :
    lm3HiB11ba_evBoxOk 2 ⟨101, 105, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_32 :
    lm3HiB11ba_evBoxOk 2 ⟨105, 109, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_33 :
    lm3HiB11ba_evBoxOk 2 ⟨109, 113, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_34 :
    lm3HiB11ba_evBoxOk 2 ⟨113, 117, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_35 :
    lm3HiB11ba_evBoxOk 2 ⟨117, 121, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_36 :
    lm3HiB11ba_evBoxOk 2 ⟨121, 125, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_37 :
    lm3HiB11ba_evBoxOk 2 ⟨125, 129, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_38 :
    lm3HiB11ba_evBoxOk 2 ⟨129, 137, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_39 :
    lm3HiB11ba_evBoxOk 2 ⟨137, 145, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_40 :
    lm3HiB11ba_evBoxOk 2 ⟨145, 153, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_41 :
    lm3HiB11ba_evBoxOk 2 ⟨153, 161, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_42 :
    lm3HiB11ba_evBoxOk 2 ⟨161, 169, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_43 :
    lm3HiB11ba_evBoxOk 2 ⟨169, 177, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_44 :
    lm3HiB11ba_evBoxOk 2 ⟨177, 185, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_45 :
    lm3HiB11ba_evBoxOk 2 ⟨185, 201, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_46 :
    lm3HiB11ba_evBoxOk 2 ⟨201, 217, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_47 :
    lm3HiB11ba_evBoxOk 2 ⟨217, 233, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_48 :
    lm3HiB11ba_evBoxOk 2 ⟨233, 249, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_49 :
    lm3HiB11ba_evBoxOk 2 ⟨249, 265, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_50 :
    lm3HiB11ba_evBoxOk 2 ⟨265, 281, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_51 :
    lm3HiB11ba_evBoxOk 2 ⟨281, 297, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_52 :
    lm3HiB11ba_evBoxOk 2 ⟨297, 313, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_53 :
    lm3HiB11ba_evBoxOk 2 ⟨313, 345, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_54 :
    lm3HiB11ba_evBoxOk 2 ⟨345, 377, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_55 :
    lm3HiB11ba_evBoxOk 2 ⟨377, 409, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_56 :
    lm3HiB11ba_evBoxOk 2 ⟨409, 441, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_57 :
    lm3HiB11ba_evBoxOk 2 ⟨441, 473, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev2_58 :
    lm3HiB11ba_evBoxOk 2 ⟨473, 512, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      lm3HiB11ba_m11Col lm3HiB11ba_m12Col lm3HiB11ba_m22Col
      lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      2 32 1 3 1 lm3HiB11ba_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev2_58 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
