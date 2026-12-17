/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbaCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5060, 0.5090] x [1.134375, 1.1421875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm3HiB01bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB01bba_ev4_0 :
    lm3HiB01bba_evBoxOk 4 ⟨80, 81, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_1 :
    lm3HiB01bba_evBoxOk 4 ⟨81, 82, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_2 :
    lm3HiB01bba_evBoxOk 4 ⟨82, 83, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_3 :
    lm3HiB01bba_evBoxOk 4 ⟨83, 84, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_4 :
    lm3HiB01bba_evBoxOk 4 ⟨84, 85, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_5 :
    lm3HiB01bba_evBoxOk 4 ⟨85, 86, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_6 :
    lm3HiB01bba_evBoxOk 4 ⟨86, 87, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_7 :
    lm3HiB01bba_evBoxOk 4 ⟨87, 88, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_8 :
    lm3HiB01bba_evBoxOk 4 ⟨88, 89, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_9 :
    lm3HiB01bba_evBoxOk 4 ⟨89, 90, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_10 :
    lm3HiB01bba_evBoxOk 4 ⟨90, 91, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_11 :
    lm3HiB01bba_evBoxOk 4 ⟨91, 93, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_12 :
    lm3HiB01bba_evBoxOk 4 ⟨93, 95, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_13 :
    lm3HiB01bba_evBoxOk 4 ⟨95, 97, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_14 :
    lm3HiB01bba_evBoxOk 4 ⟨97, 99, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_15 :
    lm3HiB01bba_evBoxOk 4 ⟨99, 101, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_16 :
    lm3HiB01bba_evBoxOk 4 ⟨101, 103, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_17 :
    lm3HiB01bba_evBoxOk 4 ⟨103, 105, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_18 :
    lm3HiB01bba_evBoxOk 4 ⟨105, 107, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_19 :
    lm3HiB01bba_evBoxOk 4 ⟨107, 109, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_20 :
    lm3HiB01bba_evBoxOk 4 ⟨109, 111, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_21 :
    lm3HiB01bba_evBoxOk 4 ⟨111, 113, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_22 :
    lm3HiB01bba_evBoxOk 4 ⟨113, 115, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_23 :
    lm3HiB01bba_evBoxOk 4 ⟨115, 117, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_24 :
    lm3HiB01bba_evBoxOk 4 ⟨117, 119, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_25 :
    lm3HiB01bba_evBoxOk 4 ⟨119, 121, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_26 :
    lm3HiB01bba_evBoxOk 4 ⟨121, 123, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_27 :
    lm3HiB01bba_evBoxOk 4 ⟨123, 125, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_28 :
    lm3HiB01bba_evBoxOk 4 ⟨125, 129, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_29 :
    lm3HiB01bba_evBoxOk 4 ⟨129, 133, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_30 :
    lm3HiB01bba_evBoxOk 4 ⟨133, 137, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_31 :
    lm3HiB01bba_evBoxOk 4 ⟨137, 141, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_32 :
    lm3HiB01bba_evBoxOk 4 ⟨141, 145, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_33 :
    lm3HiB01bba_evBoxOk 4 ⟨145, 149, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_34 :
    lm3HiB01bba_evBoxOk 4 ⟨149, 157, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_35 :
    lm3HiB01bba_evBoxOk 4 ⟨157, 165, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_36 :
    lm3HiB01bba_evBoxOk 4 ⟨165, 173, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_37 :
    lm3HiB01bba_evBoxOk 4 ⟨173, 181, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_38 :
    lm3HiB01bba_evBoxOk 4 ⟨181, 189, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_39 :
    lm3HiB01bba_evBoxOk 4 ⟨189, 197, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_40 :
    lm3HiB01bba_evBoxOk 4 ⟨197, 205, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_41 :
    lm3HiB01bba_evBoxOk 4 ⟨205, 221, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_42 :
    lm3HiB01bba_evBoxOk 4 ⟨221, 237, 16, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_43 :
    lm3HiB01bba_evBoxOk 4 ⟨237, 253, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_44 :
    lm3HiB01bba_evBoxOk 4 ⟨253, 269, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_45 :
    lm3HiB01bba_evBoxOk 4 ⟨269, 285, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_46 :
    lm3HiB01bba_evBoxOk 4 ⟨285, 301, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_47 :
    lm3HiB01bba_evBoxOk 4 ⟨301, 317, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_48 :
    lm3HiB01bba_evBoxOk 4 ⟨317, 349, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_49 :
    lm3HiB01bba_evBoxOk 4 ⟨349, 381, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_50 :
    lm3HiB01bba_evBoxOk 4 ⟨381, 413, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_51 :
    lm3HiB01bba_evBoxOk 4 ⟨413, 445, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_52 :
    lm3HiB01bba_evBoxOk 4 ⟨445, 477, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB01bba_ev4_53 :
    lm3HiB01bba_evBoxOk 4 ⟨477, 512, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB01bba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bba_m11 lm3HiB01bba_m12 lm3HiB01bba_m22
      lm3HiB01bba_m11Col lm3HiB01bba_m12Col lm3HiB01bba_m22Col
      lm3HiB01bba_hsI lm3HiB01bba_hσI lm3HiB01bba_heI
      4 32 1 5 1 lm3HiB01bba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bba_ev4_53 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
