/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bCore

/-!
# Mixed Even Continuum Chunk 5 for `[0.5045, 0.5060] x [1.17125, 1.1775]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `lm216b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216b_ev10_0 :
    lm216b_evBoxOk 10 ⟨44, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_1 :
    lm216b_evBoxOk 10 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_2 :
    lm216b_evBoxOk 10 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_3 :
    lm216b_evBoxOk 10 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_4 :
    lm216b_evBoxOk 10 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_5 :
    lm216b_evBoxOk 10 ⟨49, 50, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_6 :
    lm216b_evBoxOk 10 ⟨100, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_7 :
    lm216b_evBoxOk 10 ⟨101, 102, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_8 :
    lm216b_evBoxOk 10 ⟨102, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_9 :
    lm216b_evBoxOk 10 ⟨103, 104, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_10 :
    lm216b_evBoxOk 10 ⟨104, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_11 :
    lm216b_evBoxOk 10 ⟨105, 106, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_12 :
    lm216b_evBoxOk 10 ⟨106, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_13 :
    lm216b_evBoxOk 10 ⟨107, 108, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_14 :
    lm216b_evBoxOk 10 ⟨108, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_15 :
    lm216b_evBoxOk 10 ⟨109, 110, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_16 :
    lm216b_evBoxOk 10 ⟨110, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_17 :
    lm216b_evBoxOk 10 ⟨111, 113, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_18 :
    lm216b_evBoxOk 10 ⟨113, 115, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_19 :
    lm216b_evBoxOk 10 ⟨115, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_20 :
    lm216b_evBoxOk 10 ⟨117, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_21 :
    lm216b_evBoxOk 10 ⟨119, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_22 :
    lm216b_evBoxOk 10 ⟨121, 123, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_23 :
    lm216b_evBoxOk 10 ⟨123, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_24 :
    lm216b_evBoxOk 10 ⟨125, 127, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_25 :
    lm216b_evBoxOk 10 ⟨127, 129, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_26 :
    lm216b_evBoxOk 10 ⟨129, 131, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_27 :
    lm216b_evBoxOk 10 ⟨131, 135, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_28 :
    lm216b_evBoxOk 10 ⟨135, 139, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_29 :
    lm216b_evBoxOk 10 ⟨139, 143, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_30 :
    lm216b_evBoxOk 10 ⟨143, 147, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_31 :
    lm216b_evBoxOk 10 ⟨147, 151, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_32 :
    lm216b_evBoxOk 10 ⟨151, 155, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_33 :
    lm216b_evBoxOk 10 ⟨155, 159, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_34 :
    lm216b_evBoxOk 10 ⟨159, 163, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_35 :
    lm216b_evBoxOk 10 ⟨163, 167, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_36 :
    lm216b_evBoxOk 10 ⟨167, 171, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_37 :
    lm216b_evBoxOk 10 ⟨171, 175, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_38 :
    lm216b_evBoxOk 10 ⟨175, 179, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_39 :
    lm216b_evBoxOk 10 ⟨179, 183, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_40 :
    lm216b_evBoxOk 10 ⟨183, 187, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_41 :
    lm216b_evBoxOk 10 ⟨187, 195, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_42 :
    lm216b_evBoxOk 10 ⟨195, 203, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_43 :
    lm216b_evBoxOk 10 ⟨203, 211, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_44 :
    lm216b_evBoxOk 10 ⟨211, 219, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_45 :
    lm216b_evBoxOk 10 ⟨219, 227, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_46 :
    lm216b_evBoxOk 10 ⟨227, 235, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_47 :
    lm216b_evBoxOk 10 ⟨235, 243, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_48 :
    lm216b_evBoxOk 10 ⟨243, 251, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_49 :
    lm216b_evBoxOk 10 ⟨251, 259, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_50 :
    lm216b_evBoxOk 10 ⟨259, 267, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_51 :
    lm216b_evBoxOk 10 ⟨267, 275, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_52 :
    lm216b_evBoxOk 10 ⟨275, 283, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_53 :
    lm216b_evBoxOk 10 ⟨283, 291, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_54 :
    lm216b_evBoxOk 10 ⟨291, 299, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_55 :
    lm216b_evBoxOk 10 ⟨299, 307, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev10_56 :
    lm216b_evBoxOk 10 ⟨307, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm216b_ev10_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      10 40 1 11 1 lm216b_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev10_56 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
