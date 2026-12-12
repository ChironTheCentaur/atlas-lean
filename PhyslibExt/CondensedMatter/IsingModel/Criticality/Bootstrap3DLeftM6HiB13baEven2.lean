/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13baCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5145, 0.5170] x [1.18125, 1.190625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm6HiB13ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB13ba_ev4_0 :
    lm6HiB13ba_evBoxOk 4 ⟨160, 161, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_1 :
    lm6HiB13ba_evBoxOk 4 ⟨161, 163, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_2 :
    lm6HiB13ba_evBoxOk 4 ⟨163, 165, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_3 :
    lm6HiB13ba_evBoxOk 4 ⟨165, 167, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_4 :
    lm6HiB13ba_evBoxOk 4 ⟨167, 169, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_5 :
    lm6HiB13ba_evBoxOk 4 ⟨169, 171, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_6 :
    lm6HiB13ba_evBoxOk 4 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_7 :
    lm6HiB13ba_evBoxOk 4 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_8 :
    lm6HiB13ba_evBoxOk 4 ⟨175, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_9 :
    lm6HiB13ba_evBoxOk 4 ⟨177, 179, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_10 :
    lm6HiB13ba_evBoxOk 4 ⟨179, 181, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_11 :
    lm6HiB13ba_evBoxOk 4 ⟨181, 183, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_12 :
    lm6HiB13ba_evBoxOk 4 ⟨183, 185, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_13 :
    lm6HiB13ba_evBoxOk 4 ⟨185, 187, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_14 :
    lm6HiB13ba_evBoxOk 4 ⟨187, 189, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_15 :
    lm6HiB13ba_evBoxOk 4 ⟨189, 191, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_16 :
    lm6HiB13ba_evBoxOk 4 ⟨191, 195, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_17 :
    lm6HiB13ba_evBoxOk 4 ⟨195, 199, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_18 :
    lm6HiB13ba_evBoxOk 4 ⟨199, 203, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_19 :
    lm6HiB13ba_evBoxOk 4 ⟨203, 207, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_20 :
    lm6HiB13ba_evBoxOk 4 ⟨207, 211, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_21 :
    lm6HiB13ba_evBoxOk 4 ⟨211, 215, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_22 :
    lm6HiB13ba_evBoxOk 4 ⟨215, 219, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_23 :
    lm6HiB13ba_evBoxOk 4 ⟨219, 223, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_24 :
    lm6HiB13ba_evBoxOk 4 ⟨223, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_25 :
    lm6HiB13ba_evBoxOk 4 ⟨227, 231, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_26 :
    lm6HiB13ba_evBoxOk 4 ⟨231, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_27 :
    lm6HiB13ba_evBoxOk 4 ⟨235, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_28 :
    lm6HiB13ba_evBoxOk 4 ⟨239, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_29 :
    lm6HiB13ba_evBoxOk 4 ⟨243, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_30 :
    lm6HiB13ba_evBoxOk 4 ⟨247, 251, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_31 :
    lm6HiB13ba_evBoxOk 4 ⟨251, 255, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_32 :
    lm6HiB13ba_evBoxOk 4 ⟨255, 259, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_33 :
    lm6HiB13ba_evBoxOk 4 ⟨259, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_34 :
    lm6HiB13ba_evBoxOk 4 ⟨267, 275, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_35 :
    lm6HiB13ba_evBoxOk 4 ⟨275, 283, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_36 :
    lm6HiB13ba_evBoxOk 4 ⟨283, 291, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_37 :
    lm6HiB13ba_evBoxOk 4 ⟨291, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_38 :
    lm6HiB13ba_evBoxOk 4 ⟨299, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_39 :
    lm6HiB13ba_evBoxOk 4 ⟨307, 323, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_40 :
    lm6HiB13ba_evBoxOk 4 ⟨323, 339, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_41 :
    lm6HiB13ba_evBoxOk 4 ⟨339, 355, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_42 :
    lm6HiB13ba_evBoxOk 4 ⟨355, 371, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_43 :
    lm6HiB13ba_evBoxOk 4 ⟨371, 387, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_44 :
    lm6HiB13ba_evBoxOk 4 ⟨387, 403, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_45 :
    lm6HiB13ba_evBoxOk 4 ⟨403, 419, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_46 :
    lm6HiB13ba_evBoxOk 4 ⟨419, 451, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_47 :
    lm6HiB13ba_evBoxOk 4 ⟨451, 483, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_48 :
    lm6HiB13ba_evBoxOk 4 ⟨483, 515, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_49 :
    lm6HiB13ba_evBoxOk 4 ⟨515, 547, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_50 :
    lm6HiB13ba_evBoxOk 4 ⟨547, 579, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_51 :
    lm6HiB13ba_evBoxOk 4 ⟨579, 611, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_52 :
    lm6HiB13ba_evBoxOk 4 ⟨611, 643, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_53 :
    lm6HiB13ba_evBoxOk 4 ⟨643, 675, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_54 :
    lm6HiB13ba_evBoxOk 4 ⟨675, 739, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_55 :
    lm6HiB13ba_evBoxOk 4 ⟨739, 803, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_56 :
    lm6HiB13ba_evBoxOk 4 ⟨803, 867, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_57 :
    lm6HiB13ba_evBoxOk 4 ⟨867, 931, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_58 :
    lm6HiB13ba_evBoxOk 4 ⟨931, 995, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_59 :
    lm6HiB13ba_evBoxOk 4 ⟨995, 1059, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_60 :
    lm6HiB13ba_evBoxOk 4 ⟨1059, 1123, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_61 :
    lm6HiB13ba_evBoxOk 4 ⟨1123, 1187, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_ev4_62 :
    lm6HiB13ba_evBoxOk 4 ⟨1187, 1280, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13ba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13ba_m11 lm6HiB13ba_m12 lm6HiB13ba_m22
      lm6HiB13ba_m11Col lm6HiB13ba_m12Col lm6HiB13ba_m22Col
      lm6HiB13ba_hsI lm6HiB13ba_hσI lm6HiB13ba_heI
      4 40 1 5 1 lm6HiB13ba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_ev4_62 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
