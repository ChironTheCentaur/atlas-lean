/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Even Continuum Chunk 4 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_ev8_0 :
    lm217ba_evBoxOk 8 ⟨72, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_1 :
    lm217ba_evBoxOk 8 ⟨73, 74, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_2 :
    lm217ba_evBoxOk 8 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_3 :
    lm217ba_evBoxOk 8 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_4 :
    lm217ba_evBoxOk 8 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_5 :
    lm217ba_evBoxOk 8 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_6 :
    lm217ba_evBoxOk 8 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_7 :
    lm217ba_evBoxOk 8 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_8 :
    lm217ba_evBoxOk 8 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_9 :
    lm217ba_evBoxOk 8 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_10 :
    lm217ba_evBoxOk 8 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_11 :
    lm217ba_evBoxOk 8 ⟨83, 84, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_12 :
    lm217ba_evBoxOk 8 ⟨84, 85, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_13 :
    lm217ba_evBoxOk 8 ⟨85, 86, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_14 :
    lm217ba_evBoxOk 8 ⟨86, 87, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_15 :
    lm217ba_evBoxOk 8 ⟨87, 88, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_16 :
    lm217ba_evBoxOk 8 ⟨88, 89, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_17 :
    lm217ba_evBoxOk 8 ⟨89, 90, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_18 :
    lm217ba_evBoxOk 8 ⟨90, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_19 :
    lm217ba_evBoxOk 8 ⟨91, 92, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_20 :
    lm217ba_evBoxOk 8 ⟨92, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_21 :
    lm217ba_evBoxOk 8 ⟨93, 94, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_22 :
    lm217ba_evBoxOk 8 ⟨94, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_23 :
    lm217ba_evBoxOk 8 ⟨95, 96, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_24 :
    lm217ba_evBoxOk 8 ⟨48, 49, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_25 :
    lm217ba_evBoxOk 8 ⟨49, 50, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_26 :
    lm217ba_evBoxOk 8 ⟨50, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_27 :
    lm217ba_evBoxOk 8 ⟨51, 52, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_28 :
    lm217ba_evBoxOk 8 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_29 :
    lm217ba_evBoxOk 8 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_30 :
    lm217ba_evBoxOk 8 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_31 :
    lm217ba_evBoxOk 8 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_32 :
    lm217ba_evBoxOk 8 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_33 :
    lm217ba_evBoxOk 8 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_34 :
    lm217ba_evBoxOk 8 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_35 :
    lm217ba_evBoxOk 8 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_36 :
    lm217ba_evBoxOk 8 ⟨60, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_37 :
    lm217ba_evBoxOk 8 ⟨61, 63, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_38 :
    lm217ba_evBoxOk 8 ⟨63, 65, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_39 :
    lm217ba_evBoxOk 8 ⟨65, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_40 :
    lm217ba_evBoxOk 8 ⟨67, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_41 :
    lm217ba_evBoxOk 8 ⟨69, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_42 :
    lm217ba_evBoxOk 8 ⟨71, 73, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_43 :
    lm217ba_evBoxOk 8 ⟨73, 75, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_44 :
    lm217ba_evBoxOk 8 ⟨75, 77, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_45 :
    lm217ba_evBoxOk 8 ⟨77, 79, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_46 :
    lm217ba_evBoxOk 8 ⟨79, 81, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_47 :
    lm217ba_evBoxOk 8 ⟨81, 83, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_48 :
    lm217ba_evBoxOk 8 ⟨83, 85, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_49 :
    lm217ba_evBoxOk 8 ⟨85, 87, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_50 :
    lm217ba_evBoxOk 8 ⟨87, 89, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_51 :
    lm217ba_evBoxOk 8 ⟨89, 91, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_52 :
    lm217ba_evBoxOk 8 ⟨91, 93, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_53 :
    lm217ba_evBoxOk 8 ⟨93, 97, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_54 :
    lm217ba_evBoxOk 8 ⟨97, 101, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_55 :
    lm217ba_evBoxOk 8 ⟨101, 105, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_56 :
    lm217ba_evBoxOk 8 ⟨105, 109, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_57 :
    lm217ba_evBoxOk 8 ⟨109, 113, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_58 :
    lm217ba_evBoxOk 8 ⟨113, 117, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_59 :
    lm217ba_evBoxOk 8 ⟨117, 121, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_60 :
    lm217ba_evBoxOk 8 ⟨121, 125, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_61 :
    lm217ba_evBoxOk 8 ⟨125, 129, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_62 :
    lm217ba_evBoxOk 8 ⟨129, 133, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_63 :
    lm217ba_evBoxOk 8 ⟨133, 137, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_64 :
    lm217ba_evBoxOk 8 ⟨137, 141, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_65 :
    lm217ba_evBoxOk 8 ⟨141, 145, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_66 :
    lm217ba_evBoxOk 8 ⟨145, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_67 :
    lm217ba_evBoxOk 8 ⟨149, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev8_68 :
    lm217ba_evBoxOk 8 ⟨153, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm217ba_ev8_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_m11 lm217ba_m12 lm217ba_m22
      lm217ba_m11Col lm217ba_m12Col lm217ba_m22Col
      lm217ba_hsI lm217ba_hσI lm217ba_heI
      8 40 1 9 1 lm217ba_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev8_68 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
