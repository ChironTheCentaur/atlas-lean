/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB01Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5120, 0.5145] x [1.08750, 1.12500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm6HiB01` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB01_ev4_0 :
    lm6HiB01_evBoxOk 4 ⟨80, 81, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_1 :
    lm6HiB01_evBoxOk 4 ⟨81, 82, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_2 :
    lm6HiB01_evBoxOk 4 ⟨82, 83, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_3 :
    lm6HiB01_evBoxOk 4 ⟨83, 84, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_4 :
    lm6HiB01_evBoxOk 4 ⟨42, 43, 8, 18, 5, 2⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_5 :
    lm6HiB01_evBoxOk 4 ⟨43, 44, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_6 :
    lm6HiB01_evBoxOk 4 ⟨44, 45, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_7 :
    lm6HiB01_evBoxOk 4 ⟨45, 46, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_8 :
    lm6HiB01_evBoxOk 4 ⟨46, 47, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_9 :
    lm6HiB01_evBoxOk 4 ⟨47, 48, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_10 :
    lm6HiB01_evBoxOk 4 ⟨48, 49, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_11 :
    lm6HiB01_evBoxOk 4 ⟨49, 50, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_12 :
    lm6HiB01_evBoxOk 4 ⟨50, 51, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_13 :
    lm6HiB01_evBoxOk 4 ⟨51, 52, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_14 :
    lm6HiB01_evBoxOk 4 ⟨52, 53, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_15 :
    lm6HiB01_evBoxOk 4 ⟨53, 54, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_16 :
    lm6HiB01_evBoxOk 4 ⟨54, 55, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_17 :
    lm6HiB01_evBoxOk 4 ⟨55, 56, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_18 :
    lm6HiB01_evBoxOk 4 ⟨56, 57, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_19 :
    lm6HiB01_evBoxOk 4 ⟨57, 59, 8, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_20 :
    lm6HiB01_evBoxOk 4 ⟨59, 61, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_21 :
    lm6HiB01_evBoxOk 4 ⟨61, 63, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_22 :
    lm6HiB01_evBoxOk 4 ⟨63, 65, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_23 :
    lm6HiB01_evBoxOk 4 ⟨65, 67, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_24 :
    lm6HiB01_evBoxOk 4 ⟨67, 69, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_25 :
    lm6HiB01_evBoxOk 4 ⟨69, 71, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_26 :
    lm6HiB01_evBoxOk 4 ⟨71, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_27 :
    lm6HiB01_evBoxOk 4 ⟨73, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_28 :
    lm6HiB01_evBoxOk 4 ⟨75, 79, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_29 :
    lm6HiB01_evBoxOk 4 ⟨79, 83, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_30 :
    lm6HiB01_evBoxOk 4 ⟨83, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_31 :
    lm6HiB01_evBoxOk 4 ⟨87, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_32 :
    lm6HiB01_evBoxOk 4 ⟨91, 95, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_33 :
    lm6HiB01_evBoxOk 4 ⟨95, 99, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_34 :
    lm6HiB01_evBoxOk 4 ⟨99, 103, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_35 :
    lm6HiB01_evBoxOk 4 ⟨103, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_36 :
    lm6HiB01_evBoxOk 4 ⟨111, 119, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_37 :
    lm6HiB01_evBoxOk 4 ⟨119, 127, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_38 :
    lm6HiB01_evBoxOk 4 ⟨127, 135, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_39 :
    lm6HiB01_evBoxOk 4 ⟨135, 143, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_40 :
    lm6HiB01_evBoxOk 4 ⟨143, 151, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_41 :
    lm6HiB01_evBoxOk 4 ⟨151, 159, 8, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_42 :
    lm6HiB01_evBoxOk 4 ⟨159, 167, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_43 :
    lm6HiB01_evBoxOk 4 ⟨167, 183, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_44 :
    lm6HiB01_evBoxOk 4 ⟨183, 199, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_45 :
    lm6HiB01_evBoxOk 4 ⟨199, 215, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_46 :
    lm6HiB01_evBoxOk 4 ⟨215, 231, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_47 :
    lm6HiB01_evBoxOk 4 ⟨231, 247, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_48 :
    lm6HiB01_evBoxOk 4 ⟨247, 263, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_49 :
    lm6HiB01_evBoxOk 4 ⟨263, 279, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_50 :
    lm6HiB01_evBoxOk 4 ⟨279, 295, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB01_ev4_51 :
    lm6HiB01_evBoxOk 4 ⟨295, 320, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB01_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB01_m11 lm6HiB01_m12 lm6HiB01_m22
      lm6HiB01_m11Col lm6HiB01_m12Col lm6HiB01_m22Col
      lm6HiB01_hsI lm6HiB01_hσI lm6HiB01_heI
      4 40 1 5 1 lm6HiB01_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB01_ev4_51 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
