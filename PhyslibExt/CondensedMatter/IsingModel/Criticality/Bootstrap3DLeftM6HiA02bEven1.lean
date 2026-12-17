/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5120, 0.5145] x [1.0250, 1.0500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm6HiA02b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA02b_ev2_0 :
    lm6HiA02b_evBoxOk 2 ⟨96, 97, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_1 :
    lm6HiA02b_evBoxOk 2 ⟨97, 99, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_2 :
    lm6HiA02b_evBoxOk 2 ⟨99, 101, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_3 :
    lm6HiA02b_evBoxOk 2 ⟨101, 105, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_4 :
    lm6HiA02b_evBoxOk 2 ⟨105, 109, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_5 :
    lm6HiA02b_evBoxOk 2 ⟨109, 113, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_6 :
    lm6HiA02b_evBoxOk 2 ⟨113, 117, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_7 :
    lm6HiA02b_evBoxOk 2 ⟨117, 121, 32, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_8 :
    lm6HiA02b_evBoxOk 2 ⟨121, 125, 32, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_9 :
    lm6HiA02b_evBoxOk 2 ⟨125, 129, 32, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_10 :
    lm6HiA02b_evBoxOk 2 ⟨129, 133, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_11 :
    lm6HiA02b_evBoxOk 2 ⟨133, 137, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_12 :
    lm6HiA02b_evBoxOk 2 ⟨137, 141, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_13 :
    lm6HiA02b_evBoxOk 2 ⟨141, 145, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_14 :
    lm6HiA02b_evBoxOk 2 ⟨145, 149, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_15 :
    lm6HiA02b_evBoxOk 2 ⟨149, 153, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_16 :
    lm6HiA02b_evBoxOk 2 ⟨153, 157, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_17 :
    lm6HiA02b_evBoxOk 2 ⟨157, 161, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_18 :
    lm6HiA02b_evBoxOk 2 ⟨161, 165, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_19 :
    lm6HiA02b_evBoxOk 2 ⟨165, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_20 :
    lm6HiA02b_evBoxOk 2 ⟨169, 171, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_21 :
    lm6HiA02b_evBoxOk 2 ⟨171, 173, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_22 :
    lm6HiA02b_evBoxOk 2 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_23 :
    lm6HiA02b_evBoxOk 2 ⟨175, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_24 :
    lm6HiA02b_evBoxOk 2 ⟨177, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_25 :
    lm6HiA02b_evBoxOk 2 ⟨179, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_26 :
    lm6HiA02b_evBoxOk 2 ⟨181, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_27 :
    lm6HiA02b_evBoxOk 2 ⟨183, 185, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_28 :
    lm6HiA02b_evBoxOk 2 ⟨185, 187, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_29 :
    lm6HiA02b_evBoxOk 2 ⟨187, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_30 :
    lm6HiA02b_evBoxOk 2 ⟨191, 195, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_31 :
    lm6HiA02b_evBoxOk 2 ⟨195, 199, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_32 :
    lm6HiA02b_evBoxOk 2 ⟨199, 203, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_33 :
    lm6HiA02b_evBoxOk 2 ⟨203, 211, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_34 :
    lm6HiA02b_evBoxOk 2 ⟨211, 219, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_35 :
    lm6HiA02b_evBoxOk 2 ⟨219, 227, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_36 :
    lm6HiA02b_evBoxOk 2 ⟨227, 235, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_37 :
    lm6HiA02b_evBoxOk 2 ⟨235, 243, 32, 17, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_38 :
    lm6HiA02b_evBoxOk 2 ⟨243, 259, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_39 :
    lm6HiA02b_evBoxOk 2 ⟨259, 275, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_40 :
    lm6HiA02b_evBoxOk 2 ⟨275, 291, 32, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_41 :
    lm6HiA02b_evBoxOk 2 ⟨291, 307, 32, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_42 :
    lm6HiA02b_evBoxOk 2 ⟨307, 323, 32, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_43 :
    lm6HiA02b_evBoxOk 2 ⟨323, 339, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_44 :
    lm6HiA02b_evBoxOk 2 ⟨339, 371, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_45 :
    lm6HiA02b_evBoxOk 2 ⟨371, 403, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_46 :
    lm6HiA02b_evBoxOk 2 ⟨403, 435, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_47 :
    lm6HiA02b_evBoxOk 2 ⟨435, 467, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_48 :
    lm6HiA02b_evBoxOk 2 ⟨467, 499, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_49 :
    lm6HiA02b_evBoxOk 2 ⟨499, 531, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_50 :
    lm6HiA02b_evBoxOk 2 ⟨531, 595, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_51 :
    lm6HiA02b_evBoxOk 2 ⟨595, 659, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_52 :
    lm6HiA02b_evBoxOk 2 ⟨659, 723, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_53 :
    lm6HiA02b_evBoxOk 2 ⟨723, 787, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_54 :
    lm6HiA02b_evBoxOk 2 ⟨787, 851, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_55 :
    lm6HiA02b_evBoxOk 2 ⟨851, 915, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_56 :
    lm6HiA02b_evBoxOk 2 ⟨915, 979, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_57 :
    lm6HiA02b_evBoxOk 2 ⟨979, 1107, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_58 :
    lm6HiA02b_evBoxOk 2 ⟨2214, 2387, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev2_59 :
    lm6HiA02b_evBoxOk 2 ⟨2387, 2560, 64, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiA02b_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      2 40 1 3 1 lm6HiA02b_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev2_59 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
