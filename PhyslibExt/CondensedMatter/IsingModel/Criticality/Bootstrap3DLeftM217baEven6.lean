/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Even Continuum Chunk 6 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_ev12_0 :
    lm217ba_evBoxOk 12 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_1 :
    lm217ba_evBoxOk 12 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_2 :
    lm217ba_evBoxOk 12 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_3 :
    lm217ba_evBoxOk 12 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_4 :
    lm217ba_evBoxOk 12 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_5 :
    lm217ba_evBoxOk 12 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_6 :
    lm217ba_evBoxOk 12 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_7 :
    lm217ba_evBoxOk 12 ⟨59, 60, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_8 :
    lm217ba_evBoxOk 12 ⟨60, 61, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_9 :
    lm217ba_evBoxOk 12 ⟨122, 123, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_10 :
    lm217ba_evBoxOk 12 ⟨123, 124, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_11 :
    lm217ba_evBoxOk 12 ⟨124, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_12 :
    lm217ba_evBoxOk 12 ⟨125, 126, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_13 :
    lm217ba_evBoxOk 12 ⟨126, 127, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_14 :
    lm217ba_evBoxOk 12 ⟨127, 129, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_15 :
    lm217ba_evBoxOk 12 ⟨129, 131, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_16 :
    lm217ba_evBoxOk 12 ⟨131, 133, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_17 :
    lm217ba_evBoxOk 12 ⟨133, 135, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_18 :
    lm217ba_evBoxOk 12 ⟨135, 137, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_19 :
    lm217ba_evBoxOk 12 ⟨137, 139, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_20 :
    lm217ba_evBoxOk 12 ⟨139, 141, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_21 :
    lm217ba_evBoxOk 12 ⟨141, 143, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_22 :
    lm217ba_evBoxOk 12 ⟨143, 147, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_23 :
    lm217ba_evBoxOk 12 ⟨147, 151, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_24 :
    lm217ba_evBoxOk 12 ⟨151, 155, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_25 :
    lm217ba_evBoxOk 12 ⟨155, 159, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_26 :
    lm217ba_evBoxOk 12 ⟨159, 163, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_27 :
    lm217ba_evBoxOk 12 ⟨163, 167, 8, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_28 :
    lm217ba_evBoxOk 12 ⟨167, 171, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_29 :
    lm217ba_evBoxOk 12 ⟨171, 175, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_30 :
    lm217ba_evBoxOk 12 ⟨175, 179, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_31 :
    lm217ba_evBoxOk 12 ⟨179, 183, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_32 :
    lm217ba_evBoxOk 12 ⟨183, 187, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_33 :
    lm217ba_evBoxOk 12 ⟨187, 191, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_34 :
    lm217ba_evBoxOk 12 ⟨191, 199, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_35 :
    lm217ba_evBoxOk 12 ⟨199, 207, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_36 :
    lm217ba_evBoxOk 12 ⟨207, 215, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_37 :
    lm217ba_evBoxOk 12 ⟨215, 223, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_38 :
    lm217ba_evBoxOk 12 ⟨223, 231, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_39 :
    lm217ba_evBoxOk 12 ⟨231, 239, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_40 :
    lm217ba_evBoxOk 12 ⟨239, 247, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_41 :
    lm217ba_evBoxOk 12 ⟨247, 255, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_42 :
    lm217ba_evBoxOk 12 ⟨255, 263, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_43 :
    lm217ba_evBoxOk 12 ⟨263, 271, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_44 :
    lm217ba_evBoxOk 12 ⟨271, 279, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_45 :
    lm217ba_evBoxOk 12 ⟨279, 287, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_46 :
    lm217ba_evBoxOk 12 ⟨287, 295, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_47 :
    lm217ba_evBoxOk 12 ⟨295, 303, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_48 :
    lm217ba_evBoxOk 12 ⟨303, 311, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev12_49 :
    lm217ba_evBoxOk 12 ⟨311, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm217ba_ev12_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_m11 lm217ba_m12 lm217ba_m22
      lm217ba_m11Col lm217ba_m12Col lm217ba_m22Col
      lm217ba_hsI lm217ba_hσI lm217ba_heI
      12 40 1 13 1 lm217ba_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev12_49 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
