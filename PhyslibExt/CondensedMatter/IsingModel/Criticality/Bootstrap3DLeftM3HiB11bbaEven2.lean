/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbaCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5090, 0.5120] x [1.134375, 1.142187]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm3HiB11bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11bba_ev4_0 :
    lm3HiB11bba_evBoxOk 4 ⟨160, 161, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_1 :
    lm3HiB11bba_evBoxOk 4 ⟨161, 163, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_2 :
    lm3HiB11bba_evBoxOk 4 ⟨163, 165, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_3 :
    lm3HiB11bba_evBoxOk 4 ⟨165, 167, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_4 :
    lm3HiB11bba_evBoxOk 4 ⟨167, 169, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_5 :
    lm3HiB11bba_evBoxOk 4 ⟨169, 171, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_6 :
    lm3HiB11bba_evBoxOk 4 ⟨171, 173, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_7 :
    lm3HiB11bba_evBoxOk 4 ⟨173, 175, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_8 :
    lm3HiB11bba_evBoxOk 4 ⟨175, 177, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_9 :
    lm3HiB11bba_evBoxOk 4 ⟨177, 179, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_10 :
    lm3HiB11bba_evBoxOk 4 ⟨179, 181, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_11 :
    lm3HiB11bba_evBoxOk 4 ⟨181, 183, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_12 :
    lm3HiB11bba_evBoxOk 4 ⟨183, 187, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_13 :
    lm3HiB11bba_evBoxOk 4 ⟨187, 191, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_14 :
    lm3HiB11bba_evBoxOk 4 ⟨191, 195, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_15 :
    lm3HiB11bba_evBoxOk 4 ⟨195, 199, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_16 :
    lm3HiB11bba_evBoxOk 4 ⟨199, 203, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_17 :
    lm3HiB11bba_evBoxOk 4 ⟨203, 207, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_18 :
    lm3HiB11bba_evBoxOk 4 ⟨207, 211, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_19 :
    lm3HiB11bba_evBoxOk 4 ⟨211, 215, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_20 :
    lm3HiB11bba_evBoxOk 4 ⟨215, 219, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_21 :
    lm3HiB11bba_evBoxOk 4 ⟨219, 223, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_22 :
    lm3HiB11bba_evBoxOk 4 ⟨223, 227, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_23 :
    lm3HiB11bba_evBoxOk 4 ⟨227, 231, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_24 :
    lm3HiB11bba_evBoxOk 4 ⟨231, 235, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_25 :
    lm3HiB11bba_evBoxOk 4 ⟨235, 239, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_26 :
    lm3HiB11bba_evBoxOk 4 ⟨239, 243, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_27 :
    lm3HiB11bba_evBoxOk 4 ⟨243, 247, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_28 :
    lm3HiB11bba_evBoxOk 4 ⟨247, 251, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_29 :
    lm3HiB11bba_evBoxOk 4 ⟨251, 259, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_30 :
    lm3HiB11bba_evBoxOk 4 ⟨259, 267, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_31 :
    lm3HiB11bba_evBoxOk 4 ⟨267, 275, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_32 :
    lm3HiB11bba_evBoxOk 4 ⟨275, 283, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_33 :
    lm3HiB11bba_evBoxOk 4 ⟨283, 291, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_34 :
    lm3HiB11bba_evBoxOk 4 ⟨291, 299, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_35 :
    lm3HiB11bba_evBoxOk 4 ⟨299, 315, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_36 :
    lm3HiB11bba_evBoxOk 4 ⟨315, 331, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_37 :
    lm3HiB11bba_evBoxOk 4 ⟨331, 347, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_38 :
    lm3HiB11bba_evBoxOk 4 ⟨347, 363, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_39 :
    lm3HiB11bba_evBoxOk 4 ⟨363, 379, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_40 :
    lm3HiB11bba_evBoxOk 4 ⟨379, 395, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_41 :
    lm3HiB11bba_evBoxOk 4 ⟨395, 411, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_42 :
    lm3HiB11bba_evBoxOk 4 ⟨411, 443, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_43 :
    lm3HiB11bba_evBoxOk 4 ⟨443, 475, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_44 :
    lm3HiB11bba_evBoxOk 4 ⟨475, 507, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_45 :
    lm3HiB11bba_evBoxOk 4 ⟨507, 539, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_46 :
    lm3HiB11bba_evBoxOk 4 ⟨539, 571, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_47 :
    lm3HiB11bba_evBoxOk 4 ⟨571, 603, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_48 :
    lm3HiB11bba_evBoxOk 4 ⟨603, 635, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_49 :
    lm3HiB11bba_evBoxOk 4 ⟨635, 699, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_50 :
    lm3HiB11bba_evBoxOk 4 ⟨699, 763, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_51 :
    lm3HiB11bba_evBoxOk 4 ⟨763, 827, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_52 :
    lm3HiB11bba_evBoxOk 4 ⟨827, 891, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_53 :
    lm3HiB11bba_evBoxOk 4 ⟨891, 955, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev4_54 :
    lm3HiB11bba_evBoxOk 4 ⟨955, 1024, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB11bba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bba_m11 lm3HiB11bba_m12 lm3HiB11bba_m22
      lm3HiB11bba_m11Col lm3HiB11bba_m12Col lm3HiB11bba_m22Col
      lm3HiB11bba_hsI lm3HiB11bba_hσI lm3HiB11bba_heI
      4 32 1 5 1 lm3HiB11bba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev4_54 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
