/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Core

/-!
# Mixed Even Continuum Chunk 1 for `[0.5030, 0.5060] x [0.9000, 0.9500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm1Hi10` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi10_ev2_0 :
    lm1Hi10_evBoxOk 2 ⟨96, 97, 32, 17, 6, 2⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_1 :
    lm1Hi10_evBoxOk 2 ⟨97, 99, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_2 :
    lm1Hi10_evBoxOk 2 ⟨99, 103, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_3 :
    lm1Hi10_evBoxOk 2 ⟨103, 107, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_4 :
    lm1Hi10_evBoxOk 2 ⟨107, 111, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_5 :
    lm1Hi10_evBoxOk 2 ⟨111, 115, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_6 :
    lm1Hi10_evBoxOk 2 ⟨115, 119, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_7 :
    lm1Hi10_evBoxOk 2 ⟨119, 123, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_8 :
    lm1Hi10_evBoxOk 2 ⟨123, 127, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_9 :
    lm1Hi10_evBoxOk 2 ⟨127, 131, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_10 :
    lm1Hi10_evBoxOk 2 ⟨131, 135, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_11 :
    lm1Hi10_evBoxOk 2 ⟨135, 139, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_12 :
    lm1Hi10_evBoxOk 2 ⟨139, 143, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_13 :
    lm1Hi10_evBoxOk 2 ⟨143, 147, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_14 :
    lm1Hi10_evBoxOk 2 ⟨147, 151, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_15 :
    lm1Hi10_evBoxOk 2 ⟨151, 155, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_16 :
    lm1Hi10_evBoxOk 2 ⟨155, 159, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_17 :
    lm1Hi10_evBoxOk 2 ⟨159, 163, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_18 :
    lm1Hi10_evBoxOk 2 ⟨163, 167, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_19 :
    lm1Hi10_evBoxOk 2 ⟨167, 171, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_20 :
    lm1Hi10_evBoxOk 2 ⟨171, 175, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_21 :
    lm1Hi10_evBoxOk 2 ⟨175, 179, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_22 :
    lm1Hi10_evBoxOk 2 ⟨179, 183, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_23 :
    lm1Hi10_evBoxOk 2 ⟨183, 187, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_24 :
    lm1Hi10_evBoxOk 2 ⟨187, 195, 32, 16, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_25 :
    lm1Hi10_evBoxOk 2 ⟨195, 203, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_26 :
    lm1Hi10_evBoxOk 2 ⟨203, 211, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_27 :
    lm1Hi10_evBoxOk 2 ⟨211, 219, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_28 :
    lm1Hi10_evBoxOk 2 ⟨219, 227, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_29 :
    lm1Hi10_evBoxOk 2 ⟨227, 235, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_30 :
    lm1Hi10_evBoxOk 2 ⟨235, 243, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_31 :
    lm1Hi10_evBoxOk 2 ⟨243, 251, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_32 :
    lm1Hi10_evBoxOk 2 ⟨251, 259, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_33 :
    lm1Hi10_evBoxOk 2 ⟨259, 267, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_34 :
    lm1Hi10_evBoxOk 2 ⟨267, 283, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_35 :
    lm1Hi10_evBoxOk 2 ⟨283, 299, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_36 :
    lm1Hi10_evBoxOk 2 ⟨299, 315, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_37 :
    lm1Hi10_evBoxOk 2 ⟨315, 331, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_38 :
    lm1Hi10_evBoxOk 2 ⟨331, 347, 32, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_39 :
    lm1Hi10_evBoxOk 2 ⟨347, 363, 32, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_40 :
    lm1Hi10_evBoxOk 2 ⟨363, 379, 32, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_41 :
    lm1Hi10_evBoxOk 2 ⟨379, 395, 32, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_42 :
    lm1Hi10_evBoxOk 2 ⟨395, 411, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_43 :
    lm1Hi10_evBoxOk 2 ⟨411, 427, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_44 :
    lm1Hi10_evBoxOk 2 ⟨427, 459, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_45 :
    lm1Hi10_evBoxOk 2 ⟨459, 491, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_46 :
    lm1Hi10_evBoxOk 2 ⟨491, 523, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_47 :
    lm1Hi10_evBoxOk 2 ⟨523, 555, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_48 :
    lm1Hi10_evBoxOk 2 ⟨555, 587, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_49 :
    lm1Hi10_evBoxOk 2 ⟨587, 619, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_50 :
    lm1Hi10_evBoxOk 2 ⟨619, 651, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_51 :
    lm1Hi10_evBoxOk 2 ⟨651, 683, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_52 :
    lm1Hi10_evBoxOk 2 ⟨683, 715, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_53 :
    lm1Hi10_evBoxOk 2 ⟨715, 779, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_54 :
    lm1Hi10_evBoxOk 2 ⟨779, 843, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_55 :
    lm1Hi10_evBoxOk 2 ⟨843, 907, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_56 :
    lm1Hi10_evBoxOk 2 ⟨907, 971, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_57 :
    lm1Hi10_evBoxOk 2 ⟨971, 1035, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_58 :
    lm1Hi10_evBoxOk 2 ⟨2070, 2187, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev2_59 :
    lm1Hi10_evBoxOk 2 ⟨2187, 2304, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Hi10_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi10_m11 lm1Hi10_m12 lm1Hi10_m22
      lm1Hi10_m11Col lm1Hi10_m12Col lm1Hi10_m22Col
      lm1Hi10_hsI lm1Hi10_hσI lm1Hi10_heI
      2 36 1 3 1 lm1Hi10_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev2_59 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
