/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5145, 0.5170] x [1.05000, 1.08750]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm6HiB10` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB10_ev4_0 :
    lm6HiB10_evBoxOk 4 ⟨320, 321, 64, 18, 6, 2⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_1 :
    lm6HiB10_evBoxOk 4 ⟨321, 323, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_2 :
    lm6HiB10_evBoxOk 4 ⟨323, 327, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_3 :
    lm6HiB10_evBoxOk 4 ⟨327, 331, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_4 :
    lm6HiB10_evBoxOk 4 ⟨331, 339, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_5 :
    lm6HiB10_evBoxOk 4 ⟨339, 347, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_6 :
    lm6HiB10_evBoxOk 4 ⟨347, 355, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_7 :
    lm6HiB10_evBoxOk 4 ⟨355, 363, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_8 :
    lm6HiB10_evBoxOk 4 ⟨363, 371, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_9 :
    lm6HiB10_evBoxOk 4 ⟨371, 379, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_10 :
    lm6HiB10_evBoxOk 4 ⟨379, 387, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_11 :
    lm6HiB10_evBoxOk 4 ⟨387, 395, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_12 :
    lm6HiB10_evBoxOk 4 ⟨395, 403, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_13 :
    lm6HiB10_evBoxOk 4 ⟨403, 419, 64, 17, 5, 2⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_14 :
    lm6HiB10_evBoxOk 4 ⟨419, 435, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_15 :
    lm6HiB10_evBoxOk 4 ⟨435, 451, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_16 :
    lm6HiB10_evBoxOk 4 ⟨451, 467, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_17 :
    lm6HiB10_evBoxOk 4 ⟨467, 483, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_18 :
    lm6HiB10_evBoxOk 4 ⟨483, 499, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_19 :
    lm6HiB10_evBoxOk 4 ⟨499, 515, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_20 :
    lm6HiB10_evBoxOk 4 ⟨515, 531, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_21 :
    lm6HiB10_evBoxOk 4 ⟨531, 547, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_22 :
    lm6HiB10_evBoxOk 4 ⟨547, 563, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_23 :
    lm6HiB10_evBoxOk 4 ⟨563, 579, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_24 :
    lm6HiB10_evBoxOk 4 ⟨579, 595, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_25 :
    lm6HiB10_evBoxOk 4 ⟨595, 627, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_26 :
    lm6HiB10_evBoxOk 4 ⟨627, 659, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_27 :
    lm6HiB10_evBoxOk 4 ⟨659, 691, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_28 :
    lm6HiB10_evBoxOk 4 ⟨691, 723, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_29 :
    lm6HiB10_evBoxOk 4 ⟨723, 755, 64, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_30 :
    lm6HiB10_evBoxOk 4 ⟨755, 787, 64, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_31 :
    lm6HiB10_evBoxOk 4 ⟨787, 819, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_32 :
    lm6HiB10_evBoxOk 4 ⟨819, 883, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_33 :
    lm6HiB10_evBoxOk 4 ⟨883, 947, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_34 :
    lm6HiB10_evBoxOk 4 ⟨947, 1011, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_35 :
    lm6HiB10_evBoxOk 4 ⟨1011, 1075, 64, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_36 :
    lm6HiB10_evBoxOk 4 ⟨1075, 1139, 64, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_37 :
    lm6HiB10_evBoxOk 4 ⟨1139, 1203, 64, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_38 :
    lm6HiB10_evBoxOk 4 ⟨1203, 1267, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_39 :
    lm6HiB10_evBoxOk 4 ⟨1267, 1331, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_40 :
    lm6HiB10_evBoxOk 4 ⟨1331, 1459, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_41 :
    lm6HiB10_evBoxOk 4 ⟨1459, 1587, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_42 :
    lm6HiB10_evBoxOk 4 ⟨1587, 1715, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_43 :
    lm6HiB10_evBoxOk 4 ⟨1715, 1843, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_44 :
    lm6HiB10_evBoxOk 4 ⟨1843, 1971, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_45 :
    lm6HiB10_evBoxOk 4 ⟨1971, 2099, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_46 :
    lm6HiB10_evBoxOk 4 ⟨2099, 2227, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_47 :
    lm6HiB10_evBoxOk 4 ⟨2227, 2355, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB10_ev4_48 :
    lm6HiB10_evBoxOk 4 ⟨2355, 2560, 64, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB10_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB10_m11 lm6HiB10_m12 lm6HiB10_m22
      lm6HiB10_m11Col lm6HiB10_m12Col lm6HiB10_m22Col
      lm6HiB10_hsI lm6HiB10_hσI lm6HiB10_heI
      4 40 1 5 1 lm6HiB10_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_ev4_48 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
