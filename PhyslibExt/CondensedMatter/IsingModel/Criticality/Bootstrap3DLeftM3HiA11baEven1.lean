/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11baCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5090, 0.5120] x [0.9938, 1.0094]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3HiA11ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA11ba_ev2_0 :
    lm3HiA11ba_evBoxOk 2 ⟨96, 97, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_1 :
    lm3HiA11ba_evBoxOk 2 ⟨97, 99, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_2 :
    lm3HiA11ba_evBoxOk 2 ⟨99, 103, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_3 :
    lm3HiA11ba_evBoxOk 2 ⟨103, 107, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_4 :
    lm3HiA11ba_evBoxOk 2 ⟨107, 111, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_5 :
    lm3HiA11ba_evBoxOk 2 ⟨111, 115, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_6 :
    lm3HiA11ba_evBoxOk 2 ⟨115, 119, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_7 :
    lm3HiA11ba_evBoxOk 2 ⟨119, 123, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_8 :
    lm3HiA11ba_evBoxOk 2 ⟨123, 127, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_9 :
    lm3HiA11ba_evBoxOk 2 ⟨127, 135, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_10 :
    lm3HiA11ba_evBoxOk 2 ⟨135, 143, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_11 :
    lm3HiA11ba_evBoxOk 2 ⟨143, 147, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_12 :
    lm3HiA11ba_evBoxOk 2 ⟨147, 151, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_13 :
    lm3HiA11ba_evBoxOk 2 ⟨151, 155, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_14 :
    lm3HiA11ba_evBoxOk 2 ⟨155, 159, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_15 :
    lm3HiA11ba_evBoxOk 2 ⟨159, 163, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_16 :
    lm3HiA11ba_evBoxOk 2 ⟨163, 167, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_17 :
    lm3HiA11ba_evBoxOk 2 ⟨167, 171, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_18 :
    lm3HiA11ba_evBoxOk 2 ⟨171, 175, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_19 :
    lm3HiA11ba_evBoxOk 2 ⟨175, 179, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_20 :
    lm3HiA11ba_evBoxOk 2 ⟨179, 183, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_21 :
    lm3HiA11ba_evBoxOk 2 ⟨183, 187, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_22 :
    lm3HiA11ba_evBoxOk 2 ⟨187, 191, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_23 :
    lm3HiA11ba_evBoxOk 2 ⟨191, 195, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_24 :
    lm3HiA11ba_evBoxOk 2 ⟨195, 203, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_25 :
    lm3HiA11ba_evBoxOk 2 ⟨203, 211, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_26 :
    lm3HiA11ba_evBoxOk 2 ⟨211, 219, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_27 :
    lm3HiA11ba_evBoxOk 2 ⟨219, 227, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_28 :
    lm3HiA11ba_evBoxOk 2 ⟨227, 235, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_29 :
    lm3HiA11ba_evBoxOk 2 ⟨235, 251, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_30 :
    lm3HiA11ba_evBoxOk 2 ⟨251, 267, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_31 :
    lm3HiA11ba_evBoxOk 2 ⟨267, 283, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_32 :
    lm3HiA11ba_evBoxOk 2 ⟨283, 299, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_33 :
    lm3HiA11ba_evBoxOk 2 ⟨299, 315, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_34 :
    lm3HiA11ba_evBoxOk 2 ⟨315, 347, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_35 :
    lm3HiA11ba_evBoxOk 2 ⟨347, 379, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_36 :
    lm3HiA11ba_evBoxOk 2 ⟨379, 411, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_37 :
    lm3HiA11ba_evBoxOk 2 ⟨411, 443, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_38 :
    lm3HiA11ba_evBoxOk 2 ⟨443, 475, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_39 :
    lm3HiA11ba_evBoxOk 2 ⟨475, 507, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_40 :
    lm3HiA11ba_evBoxOk 2 ⟨507, 571, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_41 :
    lm3HiA11ba_evBoxOk 2 ⟨571, 635, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_42 :
    lm3HiA11ba_evBoxOk 2 ⟨635, 699, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_43 :
    lm3HiA11ba_evBoxOk 2 ⟨699, 763, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_44 :
    lm3HiA11ba_evBoxOk 2 ⟨763, 827, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_45 :
    lm3HiA11ba_evBoxOk 2 ⟨827, 891, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_46 :
    lm3HiA11ba_evBoxOk 2 ⟨891, 1019, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_ev2_47 :
    lm3HiA11ba_evBoxOk 2 ⟨1019, 1152, 32, 3, 3, 0⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_m11 lm3HiA11ba_m12 lm3HiA11ba_m22
      lm3HiA11ba_m11Col lm3HiA11ba_m12Col lm3HiA11ba_m22Col
      lm3HiA11ba_hsI lm3HiA11ba_hσI lm3HiA11ba_heI
      2 36 1 3 1 lm3HiA11ba_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_ev2_47 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
