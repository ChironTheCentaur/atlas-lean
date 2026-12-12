/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5145, 0.5170] x [1.0375, 1.0500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm6HiA12bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12bb_ev2_0 :
    lm6HiA12bb_evBoxOk 2 ⟨192, 193, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_1 :
    lm6HiA12bb_evBoxOk 2 ⟨193, 195, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_2 :
    lm6HiA12bb_evBoxOk 2 ⟨195, 199, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_3 :
    lm6HiA12bb_evBoxOk 2 ⟨199, 203, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_4 :
    lm6HiA12bb_evBoxOk 2 ⟨203, 211, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_5 :
    lm6HiA12bb_evBoxOk 2 ⟨211, 219, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_6 :
    lm6HiA12bb_evBoxOk 2 ⟨219, 227, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_7 :
    lm6HiA12bb_evBoxOk 2 ⟨227, 235, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_8 :
    lm6HiA12bb_evBoxOk 2 ⟨235, 243, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_9 :
    lm6HiA12bb_evBoxOk 2 ⟨243, 251, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_10 :
    lm6HiA12bb_evBoxOk 2 ⟨251, 259, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_11 :
    lm6HiA12bb_evBoxOk 2 ⟨259, 267, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_12 :
    lm6HiA12bb_evBoxOk 2 ⟨267, 275, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_13 :
    lm6HiA12bb_evBoxOk 2 ⟨275, 283, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_14 :
    lm6HiA12bb_evBoxOk 2 ⟨283, 291, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_15 :
    lm6HiA12bb_evBoxOk 2 ⟨291, 299, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_16 :
    lm6HiA12bb_evBoxOk 2 ⟨299, 307, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_17 :
    lm6HiA12bb_evBoxOk 2 ⟨307, 315, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_18 :
    lm6HiA12bb_evBoxOk 2 ⟨315, 323, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_19 :
    lm6HiA12bb_evBoxOk 2 ⟨323, 331, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_20 :
    lm6HiA12bb_evBoxOk 2 ⟨331, 339, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_21 :
    lm6HiA12bb_evBoxOk 2 ⟨339, 343, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_22 :
    lm6HiA12bb_evBoxOk 2 ⟨343, 347, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_23 :
    lm6HiA12bb_evBoxOk 2 ⟨347, 351, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_24 :
    lm6HiA12bb_evBoxOk 2 ⟨351, 355, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_25 :
    lm6HiA12bb_evBoxOk 2 ⟨355, 359, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_26 :
    lm6HiA12bb_evBoxOk 2 ⟨359, 363, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_27 :
    lm6HiA12bb_evBoxOk 2 ⟨363, 367, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_28 :
    lm6HiA12bb_evBoxOk 2 ⟨367, 371, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_29 :
    lm6HiA12bb_evBoxOk 2 ⟨371, 379, 64, 18, 6, 2⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_30 :
    lm6HiA12bb_evBoxOk 2 ⟨379, 387, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_31 :
    lm6HiA12bb_evBoxOk 2 ⟨387, 395, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_32 :
    lm6HiA12bb_evBoxOk 2 ⟨395, 403, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_33 :
    lm6HiA12bb_evBoxOk 2 ⟨403, 419, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_34 :
    lm6HiA12bb_evBoxOk 2 ⟨419, 435, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_35 :
    lm6HiA12bb_evBoxOk 2 ⟨435, 451, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_36 :
    lm6HiA12bb_evBoxOk 2 ⟨451, 467, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_37 :
    lm6HiA12bb_evBoxOk 2 ⟨467, 483, 64, 17, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_38 :
    lm6HiA12bb_evBoxOk 2 ⟨483, 515, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_39 :
    lm6HiA12bb_evBoxOk 2 ⟨515, 547, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_40 :
    lm6HiA12bb_evBoxOk 2 ⟨547, 579, 64, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_41 :
    lm6HiA12bb_evBoxOk 2 ⟨579, 611, 64, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_42 :
    lm6HiA12bb_evBoxOk 2 ⟨611, 643, 64, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_43 :
    lm6HiA12bb_evBoxOk 2 ⟨643, 675, 64, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_44 :
    lm6HiA12bb_evBoxOk 2 ⟨675, 739, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_45 :
    lm6HiA12bb_evBoxOk 2 ⟨739, 803, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_46 :
    lm6HiA12bb_evBoxOk 2 ⟨803, 867, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_47 :
    lm6HiA12bb_evBoxOk 2 ⟨867, 931, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_48 :
    lm6HiA12bb_evBoxOk 2 ⟨931, 995, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_49 :
    lm6HiA12bb_evBoxOk 2 ⟨995, 1059, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_50 :
    lm6HiA12bb_evBoxOk 2 ⟨1059, 1187, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_51 :
    lm6HiA12bb_evBoxOk 2 ⟨1187, 1315, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_52 :
    lm6HiA12bb_evBoxOk 2 ⟨1315, 1443, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_53 :
    lm6HiA12bb_evBoxOk 2 ⟨1443, 1571, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_54 :
    lm6HiA12bb_evBoxOk 2 ⟨1571, 1699, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_55 :
    lm6HiA12bb_evBoxOk 2 ⟨1699, 1827, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_56 :
    lm6HiA12bb_evBoxOk 2 ⟨1827, 1955, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_57 :
    lm6HiA12bb_evBoxOk 2 ⟨1955, 2211, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_58 :
    lm6HiA12bb_evBoxOk 2 ⟨4422, 4771, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_ev2_59 :
    lm6HiA12bb_evBoxOk 2 ⟨4771, 5120, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_m11 lm6HiA12bb_m12 lm6HiA12bb_m22
      lm6HiA12bb_m11Col lm6HiA12bb_m12Col lm6HiA12bb_m22Col
      lm6HiA12bb_hsI lm6HiA12bb_hσI lm6HiA12bb_heI
      2 40 1 3 1 lm6HiA12bb_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_ev2_59 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
