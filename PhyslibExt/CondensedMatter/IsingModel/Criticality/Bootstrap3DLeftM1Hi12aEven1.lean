/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5030, 0.5060] x [1.0000, 1.0225]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm1Hi12a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi12a_ev2_0 :
    lm1Hi12a_evBoxOk 2 ⟨48, 49, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_1 :
    lm1Hi12a_evBoxOk 2 ⟨49, 51, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_2 :
    lm1Hi12a_evBoxOk 2 ⟨51, 53, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_3 :
    lm1Hi12a_evBoxOk 2 ⟨53, 55, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_4 :
    lm1Hi12a_evBoxOk 2 ⟨55, 57, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_5 :
    lm1Hi12a_evBoxOk 2 ⟨57, 59, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_6 :
    lm1Hi12a_evBoxOk 2 ⟨59, 61, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_7 :
    lm1Hi12a_evBoxOk 2 ⟨61, 63, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_8 :
    lm1Hi12a_evBoxOk 2 ⟨63, 65, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_9 :
    lm1Hi12a_evBoxOk 2 ⟨65, 67, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_10 :
    lm1Hi12a_evBoxOk 2 ⟨67, 69, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_11 :
    lm1Hi12a_evBoxOk 2 ⟨69, 71, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_12 :
    lm1Hi12a_evBoxOk 2 ⟨71, 73, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_13 :
    lm1Hi12a_evBoxOk 2 ⟨73, 75, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_14 :
    lm1Hi12a_evBoxOk 2 ⟨75, 77, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_15 :
    lm1Hi12a_evBoxOk 2 ⟨77, 79, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_16 :
    lm1Hi12a_evBoxOk 2 ⟨79, 81, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_17 :
    lm1Hi12a_evBoxOk 2 ⟨81, 83, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_18 :
    lm1Hi12a_evBoxOk 2 ⟨83, 85, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_19 :
    lm1Hi12a_evBoxOk 2 ⟨85, 87, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_20 :
    lm1Hi12a_evBoxOk 2 ⟨87, 89, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_21 :
    lm1Hi12a_evBoxOk 2 ⟨89, 91, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_22 :
    lm1Hi12a_evBoxOk 2 ⟨91, 93, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_23 :
    lm1Hi12a_evBoxOk 2 ⟨93, 95, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_24 :
    lm1Hi12a_evBoxOk 2 ⟨95, 97, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_25 :
    lm1Hi12a_evBoxOk 2 ⟨97, 99, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_26 :
    lm1Hi12a_evBoxOk 2 ⟨99, 101, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_27 :
    lm1Hi12a_evBoxOk 2 ⟨101, 105, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_28 :
    lm1Hi12a_evBoxOk 2 ⟨105, 109, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_29 :
    lm1Hi12a_evBoxOk 2 ⟨109, 113, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_30 :
    lm1Hi12a_evBoxOk 2 ⟨113, 117, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_31 :
    lm1Hi12a_evBoxOk 2 ⟨117, 121, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_32 :
    lm1Hi12a_evBoxOk 2 ⟨121, 125, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_33 :
    lm1Hi12a_evBoxOk 2 ⟨125, 129, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_34 :
    lm1Hi12a_evBoxOk 2 ⟨129, 133, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_35 :
    lm1Hi12a_evBoxOk 2 ⟨133, 137, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_36 :
    lm1Hi12a_evBoxOk 2 ⟨137, 145, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_37 :
    lm1Hi12a_evBoxOk 2 ⟨145, 153, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_38 :
    lm1Hi12a_evBoxOk 2 ⟨153, 161, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_39 :
    lm1Hi12a_evBoxOk 2 ⟨161, 169, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_40 :
    lm1Hi12a_evBoxOk 2 ⟨169, 177, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_41 :
    lm1Hi12a_evBoxOk 2 ⟨177, 185, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_42 :
    lm1Hi12a_evBoxOk 2 ⟨185, 193, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_43 :
    lm1Hi12a_evBoxOk 2 ⟨193, 201, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_44 :
    lm1Hi12a_evBoxOk 2 ⟨201, 209, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_45 :
    lm1Hi12a_evBoxOk 2 ⟨209, 217, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_46 :
    lm1Hi12a_evBoxOk 2 ⟨217, 233, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_47 :
    lm1Hi12a_evBoxOk 2 ⟨233, 249, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_48 :
    lm1Hi12a_evBoxOk 2 ⟨249, 265, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_49 :
    lm1Hi12a_evBoxOk 2 ⟨265, 281, 16, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_50 :
    lm1Hi12a_evBoxOk 2 ⟨281, 297, 16, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_51 :
    lm1Hi12a_evBoxOk 2 ⟨297, 313, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_52 :
    lm1Hi12a_evBoxOk 2 ⟨313, 329, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_53 :
    lm1Hi12a_evBoxOk 2 ⟨329, 345, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_54 :
    lm1Hi12a_evBoxOk 2 ⟨345, 361, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_55 :
    lm1Hi12a_evBoxOk 2 ⟨361, 393, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_56 :
    lm1Hi12a_evBoxOk 2 ⟨393, 425, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_57 :
    lm1Hi12a_evBoxOk 2 ⟨425, 457, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_58 :
    lm1Hi12a_evBoxOk 2 ⟨457, 489, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_59 :
    lm1Hi12a_evBoxOk 2 ⟨489, 521, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_60 :
    lm1Hi12a_evBoxOk 2 ⟨1042, 1097, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev2_61 :
    lm1Hi12a_evBoxOk 2 ⟨1097, 1152, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Hi12a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      2 36 1 3 1 lm1Hi12a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev2_61 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
