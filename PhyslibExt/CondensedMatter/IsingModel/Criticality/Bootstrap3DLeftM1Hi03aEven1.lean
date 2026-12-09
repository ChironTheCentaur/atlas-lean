/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5000, 0.5030] x [1.0450, 1.0675]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm1Hi03a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi03a_ev2_0 :
    lm1Hi03a_evBoxOk 2 ⟨48, 49, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_1 :
    lm1Hi03a_evBoxOk 2 ⟨49, 50, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_2 :
    lm1Hi03a_evBoxOk 2 ⟨50, 51, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_3 :
    lm1Hi03a_evBoxOk 2 ⟨51, 53, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_4 :
    lm1Hi03a_evBoxOk 2 ⟨53, 55, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_5 :
    lm1Hi03a_evBoxOk 2 ⟨55, 57, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_6 :
    lm1Hi03a_evBoxOk 2 ⟨57, 59, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_7 :
    lm1Hi03a_evBoxOk 2 ⟨59, 61, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_8 :
    lm1Hi03a_evBoxOk 2 ⟨61, 63, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_9 :
    lm1Hi03a_evBoxOk 2 ⟨63, 65, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_10 :
    lm1Hi03a_evBoxOk 2 ⟨65, 67, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_11 :
    lm1Hi03a_evBoxOk 2 ⟨67, 69, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_12 :
    lm1Hi03a_evBoxOk 2 ⟨69, 71, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_13 :
    lm1Hi03a_evBoxOk 2 ⟨71, 73, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_14 :
    lm1Hi03a_evBoxOk 2 ⟨73, 75, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_15 :
    lm1Hi03a_evBoxOk 2 ⟨75, 77, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_16 :
    lm1Hi03a_evBoxOk 2 ⟨77, 78, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_17 :
    lm1Hi03a_evBoxOk 2 ⟨78, 79, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_18 :
    lm1Hi03a_evBoxOk 2 ⟨79, 80, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_19 :
    lm1Hi03a_evBoxOk 2 ⟨80, 81, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_20 :
    lm1Hi03a_evBoxOk 2 ⟨81, 82, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_21 :
    lm1Hi03a_evBoxOk 2 ⟨82, 83, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_22 :
    lm1Hi03a_evBoxOk 2 ⟨83, 84, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_23 :
    lm1Hi03a_evBoxOk 2 ⟨84, 85, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_24 :
    lm1Hi03a_evBoxOk 2 ⟨85, 86, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_25 :
    lm1Hi03a_evBoxOk 2 ⟨43, 44, 8, 18, 6, 2⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_26 :
    lm1Hi03a_evBoxOk 2 ⟨44, 45, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_27 :
    lm1Hi03a_evBoxOk 2 ⟨45, 46, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_28 :
    lm1Hi03a_evBoxOk 2 ⟨46, 47, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_29 :
    lm1Hi03a_evBoxOk 2 ⟨47, 48, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_30 :
    lm1Hi03a_evBoxOk 2 ⟨48, 49, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_31 :
    lm1Hi03a_evBoxOk 2 ⟨49, 50, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_32 :
    lm1Hi03a_evBoxOk 2 ⟨50, 51, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_33 :
    lm1Hi03a_evBoxOk 2 ⟨51, 52, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_34 :
    lm1Hi03a_evBoxOk 2 ⟨26, 27, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_35 :
    lm1Hi03a_evBoxOk 2 ⟨27, 28, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_36 :
    lm1Hi03a_evBoxOk 2 ⟨28, 29, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_37 :
    lm1Hi03a_evBoxOk 2 ⟨29, 30, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_38 :
    lm1Hi03a_evBoxOk 2 ⟨30, 31, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_39 :
    lm1Hi03a_evBoxOk 2 ⟨31, 32, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_40 :
    lm1Hi03a_evBoxOk 2 ⟨32, 33, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_41 :
    lm1Hi03a_evBoxOk 2 ⟨33, 34, 4, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_42 :
    lm1Hi03a_evBoxOk 2 ⟨34, 35, 4, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_43 :
    lm1Hi03a_evBoxOk 2 ⟨35, 37, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_44 :
    lm1Hi03a_evBoxOk 2 ⟨37, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_45 :
    lm1Hi03a_evBoxOk 2 ⟨39, 41, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_46 :
    lm1Hi03a_evBoxOk 2 ⟨41, 43, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_47 :
    lm1Hi03a_evBoxOk 2 ⟨43, 45, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_48 :
    lm1Hi03a_evBoxOk 2 ⟨45, 47, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_49 :
    lm1Hi03a_evBoxOk 2 ⟨47, 49, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_50 :
    lm1Hi03a_evBoxOk 2 ⟨49, 51, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_51 :
    lm1Hi03a_evBoxOk 2 ⟨51, 53, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_52 :
    lm1Hi03a_evBoxOk 2 ⟨53, 55, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_53 :
    lm1Hi03a_evBoxOk 2 ⟨55, 59, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_54 :
    lm1Hi03a_evBoxOk 2 ⟨59, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_55 :
    lm1Hi03a_evBoxOk 2 ⟨63, 67, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_56 :
    lm1Hi03a_evBoxOk 2 ⟨67, 71, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_57 :
    lm1Hi03a_evBoxOk 2 ⟨71, 75, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_58 :
    lm1Hi03a_evBoxOk 2 ⟨75, 79, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_59 :
    lm1Hi03a_evBoxOk 2 ⟨79, 83, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_60 :
    lm1Hi03a_evBoxOk 2 ⟨83, 87, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_61 :
    lm1Hi03a_evBoxOk 2 ⟨87, 91, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_62 :
    lm1Hi03a_evBoxOk 2 ⟨91, 99, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_63 :
    lm1Hi03a_evBoxOk 2 ⟨99, 107, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_64 :
    lm1Hi03a_evBoxOk 2 ⟨107, 115, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_65 :
    lm1Hi03a_evBoxOk 2 ⟨115, 123, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_66 :
    lm1Hi03a_evBoxOk 2 ⟨123, 131, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_67 :
    lm1Hi03a_evBoxOk 2 ⟨131, 139, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_68 :
    lm1Hi03a_evBoxOk 2 ⟨139, 147, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03a_ev2_69 :
    lm1Hi03a_evBoxOk 2 ⟨147, 160, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi03a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03a_m11 lm1Hi03a_m12 lm1Hi03a_m22
      lm1Hi03a_m11Col lm1Hi03a_m12Col lm1Hi03a_m22Col
      lm1Hi03a_hsI lm1Hi03a_hσI lm1Hi03a_heI
      2 40 1 3 1 lm1Hi03a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03a_ev2_69 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
