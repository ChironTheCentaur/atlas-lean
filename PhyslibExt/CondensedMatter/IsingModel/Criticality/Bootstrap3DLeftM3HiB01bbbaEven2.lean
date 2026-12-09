/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5060, 0.5075] x [1.142187, 1.150000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm3HiB01bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB01bbba_ev4_0 :
    lm3HiB01bbba_evBoxOk 4 ⟨80, 81, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_1 :
    lm3HiB01bbba_evBoxOk 4 ⟨81, 82, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_2 :
    lm3HiB01bbba_evBoxOk 4 ⟨82, 83, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_3 :
    lm3HiB01bbba_evBoxOk 4 ⟨83, 84, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_4 :
    lm3HiB01bbba_evBoxOk 4 ⟨84, 85, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_5 :
    lm3HiB01bbba_evBoxOk 4 ⟨85, 86, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_6 :
    lm3HiB01bbba_evBoxOk 4 ⟨86, 87, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_7 :
    lm3HiB01bbba_evBoxOk 4 ⟨87, 88, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_8 :
    lm3HiB01bbba_evBoxOk 4 ⟨88, 89, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_9 :
    lm3HiB01bbba_evBoxOk 4 ⟨89, 90, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_10 :
    lm3HiB01bbba_evBoxOk 4 ⟨90, 91, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_11 :
    lm3HiB01bbba_evBoxOk 4 ⟨91, 92, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_12 :
    lm3HiB01bbba_evBoxOk 4 ⟨92, 93, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_13 :
    lm3HiB01bbba_evBoxOk 4 ⟨93, 94, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_14 :
    lm3HiB01bbba_evBoxOk 4 ⟨47, 48, 8, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_15 :
    lm3HiB01bbba_evBoxOk 4 ⟨48, 49, 8, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_16 :
    lm3HiB01bbba_evBoxOk 4 ⟨49, 50, 8, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_17 :
    lm3HiB01bbba_evBoxOk 4 ⟨100, 101, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_18 :
    lm3HiB01bbba_evBoxOk 4 ⟨101, 102, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_19 :
    lm3HiB01bbba_evBoxOk 4 ⟨102, 103, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_20 :
    lm3HiB01bbba_evBoxOk 4 ⟨103, 104, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_21 :
    lm3HiB01bbba_evBoxOk 4 ⟨104, 105, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_22 :
    lm3HiB01bbba_evBoxOk 4 ⟨105, 106, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_23 :
    lm3HiB01bbba_evBoxOk 4 ⟨106, 107, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_24 :
    lm3HiB01bbba_evBoxOk 4 ⟨107, 108, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_25 :
    lm3HiB01bbba_evBoxOk 4 ⟨108, 109, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_26 :
    lm3HiB01bbba_evBoxOk 4 ⟨109, 110, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_27 :
    lm3HiB01bbba_evBoxOk 4 ⟨110, 111, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_28 :
    lm3HiB01bbba_evBoxOk 4 ⟨111, 112, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_29 :
    lm3HiB01bbba_evBoxOk 4 ⟨112, 113, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_30 :
    lm3HiB01bbba_evBoxOk 4 ⟨113, 114, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_31 :
    lm3HiB01bbba_evBoxOk 4 ⟨114, 115, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_32 :
    lm3HiB01bbba_evBoxOk 4 ⟨115, 116, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_33 :
    lm3HiB01bbba_evBoxOk 4 ⟨58, 59, 8, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_34 :
    lm3HiB01bbba_evBoxOk 4 ⟨59, 60, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_35 :
    lm3HiB01bbba_evBoxOk 4 ⟨60, 61, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_36 :
    lm3HiB01bbba_evBoxOk 4 ⟨61, 62, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_37 :
    lm3HiB01bbba_evBoxOk 4 ⟨62, 63, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_38 :
    lm3HiB01bbba_evBoxOk 4 ⟨63, 64, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_39 :
    lm3HiB01bbba_evBoxOk 4 ⟨32, 33, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_40 :
    lm3HiB01bbba_evBoxOk 4 ⟨33, 34, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_41 :
    lm3HiB01bbba_evBoxOk 4 ⟨34, 35, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_42 :
    lm3HiB01bbba_evBoxOk 4 ⟨35, 36, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_43 :
    lm3HiB01bbba_evBoxOk 4 ⟨36, 37, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_44 :
    lm3HiB01bbba_evBoxOk 4 ⟨37, 38, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_45 :
    lm3HiB01bbba_evBoxOk 4 ⟨19, 20, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_46 :
    lm3HiB01bbba_evBoxOk 4 ⟨20, 21, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_47 :
    lm3HiB01bbba_evBoxOk 4 ⟨21, 22, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_48 :
    lm3HiB01bbba_evBoxOk 4 ⟨22, 23, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_49 :
    lm3HiB01bbba_evBoxOk 4 ⟨23, 24, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_50 :
    lm3HiB01bbba_evBoxOk 4 ⟨24, 25, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_51 :
    lm3HiB01bbba_evBoxOk 4 ⟨25, 27, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_52 :
    lm3HiB01bbba_evBoxOk 4 ⟨27, 29, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_53 :
    lm3HiB01bbba_evBoxOk 4 ⟨29, 31, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_54 :
    lm3HiB01bbba_evBoxOk 4 ⟨31, 33, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_55 :
    lm3HiB01bbba_evBoxOk 4 ⟨33, 35, 2, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_56 :
    lm3HiB01bbba_evBoxOk 4 ⟨35, 37, 2, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_57 :
    lm3HiB01bbba_evBoxOk 4 ⟨37, 39, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_58 :
    lm3HiB01bbba_evBoxOk 4 ⟨39, 43, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_59 :
    lm3HiB01bbba_evBoxOk 4 ⟨43, 47, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_60 :
    lm3HiB01bbba_evBoxOk 4 ⟨47, 51, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_61 :
    lm3HiB01bbba_evBoxOk 4 ⟨51, 55, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_62 :
    lm3HiB01bbba_evBoxOk 4 ⟨55, 59, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_ev4_63 :
    lm3HiB01bbba_evBoxOk 4 ⟨59, 64, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB01bbba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_m11 lm3HiB01bbba_m12 lm3HiB01bbba_m22
      lm3HiB01bbba_m11Col lm3HiB01bbba_m12Col lm3HiB01bbba_m22Col
      lm3HiB01bbba_hsI lm3HiB01bbba_hσI lm3HiB01bbba_heI
      4 32 1 5 1 lm3HiB01bbba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_ev4_63 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
