/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1HiCapGapCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.501828125, 0.501875] x [1.0900, 1.0905]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm1HiCapGap` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1HiCapGap_ev0_0 :
    lm1HiCapGap_evBoxOk 0 ⟨96, 97, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_1 :
    lm1HiCapGap_evBoxOk 0 ⟨97, 99, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_2 :
    lm1HiCapGap_evBoxOk 0 ⟨99, 103, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_3 :
    lm1HiCapGap_evBoxOk 0 ⟨103, 107, 32, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_4 :
    lm1HiCapGap_evBoxOk 0 ⟨107, 111, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_5 :
    lm1HiCapGap_evBoxOk 0 ⟨111, 115, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_6 :
    lm1HiCapGap_evBoxOk 0 ⟨115, 123, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_7 :
    lm1HiCapGap_evBoxOk 0 ⟨123, 131, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_8 :
    lm1HiCapGap_evBoxOk 0 ⟨131, 139, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_9 :
    lm1HiCapGap_evBoxOk 0 ⟨139, 147, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_10 :
    lm1HiCapGap_evBoxOk 0 ⟨147, 155, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_11 :
    lm1HiCapGap_evBoxOk 0 ⟨155, 163, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_12 :
    lm1HiCapGap_evBoxOk 0 ⟨163, 171, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_13 :
    lm1HiCapGap_evBoxOk 0 ⟨171, 179, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_14 :
    lm1HiCapGap_evBoxOk 0 ⟨179, 187, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_15 :
    lm1HiCapGap_evBoxOk 0 ⟨187, 195, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_16 :
    lm1HiCapGap_evBoxOk 0 ⟨195, 203, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_17 :
    lm1HiCapGap_evBoxOk 0 ⟨203, 211, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_18 :
    lm1HiCapGap_evBoxOk 0 ⟨211, 219, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_19 :
    lm1HiCapGap_evBoxOk 0 ⟨219, 227, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_20 :
    lm1HiCapGap_evBoxOk 0 ⟨227, 243, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_21 :
    lm1HiCapGap_evBoxOk 0 ⟨243, 259, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_22 :
    lm1HiCapGap_evBoxOk 0 ⟨259, 275, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_23 :
    lm1HiCapGap_evBoxOk 0 ⟨275, 291, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_24 :
    lm1HiCapGap_evBoxOk 0 ⟨291, 307, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_25 :
    lm1HiCapGap_evBoxOk 0 ⟨307, 323, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_26 :
    lm1HiCapGap_evBoxOk 0 ⟨323, 339, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_27 :
    lm1HiCapGap_evBoxOk 0 ⟨339, 355, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_28 :
    lm1HiCapGap_evBoxOk 0 ⟨355, 371, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_29 :
    lm1HiCapGap_evBoxOk 0 ⟨371, 387, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_30 :
    lm1HiCapGap_evBoxOk 0 ⟨387, 403, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_31 :
    lm1HiCapGap_evBoxOk 0 ⟨403, 419, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_32 :
    lm1HiCapGap_evBoxOk 0 ⟨419, 451, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_33 :
    lm1HiCapGap_evBoxOk 0 ⟨451, 483, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_34 :
    lm1HiCapGap_evBoxOk 0 ⟨483, 515, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_35 :
    lm1HiCapGap_evBoxOk 0 ⟨515, 547, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_36 :
    lm1HiCapGap_evBoxOk 0 ⟨547, 579, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_37 :
    lm1HiCapGap_evBoxOk 0 ⟨579, 611, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_38 :
    lm1HiCapGap_evBoxOk 0 ⟨611, 643, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_39 :
    lm1HiCapGap_evBoxOk 0 ⟨643, 675, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_40 :
    lm1HiCapGap_evBoxOk 0 ⟨675, 707, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_41 :
    lm1HiCapGap_evBoxOk 0 ⟨707, 739, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_42 :
    lm1HiCapGap_evBoxOk 0 ⟨739, 803, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_43 :
    lm1HiCapGap_evBoxOk 0 ⟨803, 867, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_44 :
    lm1HiCapGap_evBoxOk 0 ⟨867, 931, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_45 :
    lm1HiCapGap_evBoxOk 0 ⟨931, 995, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_46 :
    lm1HiCapGap_evBoxOk 0 ⟨995, 1059, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_47 :
    lm1HiCapGap_evBoxOk 0 ⟨1059, 1123, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_48 :
    lm1HiCapGap_evBoxOk 0 ⟨1123, 1187, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev0_49 :
    lm1HiCapGap_evBoxOk 0 ⟨1187, 1280, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      lm1HiCapGap_m11Col lm1HiCapGap_m12Col lm1HiCapGap_m22Col
      lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      0 40 1 3 1 lm1HiCapGap_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev0_49 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
