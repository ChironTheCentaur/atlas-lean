/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5030, 0.5060] x [1.0225, 1.0450]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm1Hi12b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi12b_ev4_0 :
    lm1Hi12b_evBoxOk 4 ⟨160, 161, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_1 :
    lm1Hi12b_evBoxOk 4 ⟨161, 163, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_2 :
    lm1Hi12b_evBoxOk 4 ⟨163, 165, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_3 :
    lm1Hi12b_evBoxOk 4 ⟨165, 167, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_4 :
    lm1Hi12b_evBoxOk 4 ⟨167, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_5 :
    lm1Hi12b_evBoxOk 4 ⟨171, 175, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_6 :
    lm1Hi12b_evBoxOk 4 ⟨175, 179, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_7 :
    lm1Hi12b_evBoxOk 4 ⟨179, 183, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_8 :
    lm1Hi12b_evBoxOk 4 ⟨183, 187, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_9 :
    lm1Hi12b_evBoxOk 4 ⟨187, 191, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_10 :
    lm1Hi12b_evBoxOk 4 ⟨191, 195, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_11 :
    lm1Hi12b_evBoxOk 4 ⟨195, 199, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_12 :
    lm1Hi12b_evBoxOk 4 ⟨199, 203, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_13 :
    lm1Hi12b_evBoxOk 4 ⟨203, 207, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_14 :
    lm1Hi12b_evBoxOk 4 ⟨207, 211, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_15 :
    lm1Hi12b_evBoxOk 4 ⟨211, 215, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_16 :
    lm1Hi12b_evBoxOk 4 ⟨215, 219, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_17 :
    lm1Hi12b_evBoxOk 4 ⟨219, 223, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_18 :
    lm1Hi12b_evBoxOk 4 ⟨223, 227, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_19 :
    lm1Hi12b_evBoxOk 4 ⟨227, 231, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_20 :
    lm1Hi12b_evBoxOk 4 ⟨231, 235, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_21 :
    lm1Hi12b_evBoxOk 4 ⟨235, 239, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_22 :
    lm1Hi12b_evBoxOk 4 ⟨239, 243, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_23 :
    lm1Hi12b_evBoxOk 4 ⟨243, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_24 :
    lm1Hi12b_evBoxOk 4 ⟨251, 259, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_25 :
    lm1Hi12b_evBoxOk 4 ⟨259, 267, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_26 :
    lm1Hi12b_evBoxOk 4 ⟨267, 275, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_27 :
    lm1Hi12b_evBoxOk 4 ⟨275, 283, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_28 :
    lm1Hi12b_evBoxOk 4 ⟨283, 291, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_29 :
    lm1Hi12b_evBoxOk 4 ⟨291, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_30 :
    lm1Hi12b_evBoxOk 4 ⟨299, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_31 :
    lm1Hi12b_evBoxOk 4 ⟨307, 315, 32, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_32 :
    lm1Hi12b_evBoxOk 4 ⟨315, 331, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_33 :
    lm1Hi12b_evBoxOk 4 ⟨331, 347, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_34 :
    lm1Hi12b_evBoxOk 4 ⟨347, 363, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_35 :
    lm1Hi12b_evBoxOk 4 ⟨363, 379, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_36 :
    lm1Hi12b_evBoxOk 4 ⟨379, 395, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_37 :
    lm1Hi12b_evBoxOk 4 ⟨395, 411, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_38 :
    lm1Hi12b_evBoxOk 4 ⟨411, 427, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_39 :
    lm1Hi12b_evBoxOk 4 ⟨427, 443, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_40 :
    lm1Hi12b_evBoxOk 4 ⟨443, 459, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_41 :
    lm1Hi12b_evBoxOk 4 ⟨459, 491, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_42 :
    lm1Hi12b_evBoxOk 4 ⟨491, 523, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_43 :
    lm1Hi12b_evBoxOk 4 ⟨523, 555, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_44 :
    lm1Hi12b_evBoxOk 4 ⟨555, 587, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_45 :
    lm1Hi12b_evBoxOk 4 ⟨587, 619, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_46 :
    lm1Hi12b_evBoxOk 4 ⟨619, 651, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_47 :
    lm1Hi12b_evBoxOk 4 ⟨651, 683, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_48 :
    lm1Hi12b_evBoxOk 4 ⟨683, 715, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_49 :
    lm1Hi12b_evBoxOk 4 ⟨715, 747, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_50 :
    lm1Hi12b_evBoxOk 4 ⟨747, 811, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_51 :
    lm1Hi12b_evBoxOk 4 ⟨811, 875, 32, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_52 :
    lm1Hi12b_evBoxOk 4 ⟨875, 939, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_53 :
    lm1Hi12b_evBoxOk 4 ⟨939, 1003, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_54 :
    lm1Hi12b_evBoxOk 4 ⟨1003, 1067, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_55 :
    lm1Hi12b_evBoxOk 4 ⟨1067, 1131, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_56 :
    lm1Hi12b_evBoxOk 4 ⟨1131, 1195, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_ev4_57 :
    lm1Hi12b_evBoxOk 4 ⟨1195, 1280, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi12b_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_m11 lm1Hi12b_m12 lm1Hi12b_m22
      lm1Hi12b_m11Col lm1Hi12b_m12Col lm1Hi12b_m22Col
      lm1Hi12b_hsI lm1Hi12b_hσI lm1Hi12b_heI
      4 40 1 5 1 lm1Hi12b_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_ev4_57 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
