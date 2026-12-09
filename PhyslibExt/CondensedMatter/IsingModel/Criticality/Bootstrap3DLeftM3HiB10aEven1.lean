/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB10aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5090, 0.5120] x [1.0250, 1.0562]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3HiB10a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB10a_ev2_0 :
    lm3HiB10a_evBoxOk 2 ⟨96, 97, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_1 :
    lm3HiB10a_evBoxOk 2 ⟨97, 99, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_2 :
    lm3HiB10a_evBoxOk 2 ⟨99, 103, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_3 :
    lm3HiB10a_evBoxOk 2 ⟨103, 107, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_4 :
    lm3HiB10a_evBoxOk 2 ⟨107, 111, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_5 :
    lm3HiB10a_evBoxOk 2 ⟨111, 115, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_6 :
    lm3HiB10a_evBoxOk 2 ⟨115, 119, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_7 :
    lm3HiB10a_evBoxOk 2 ⟨119, 123, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_8 :
    lm3HiB10a_evBoxOk 2 ⟨123, 127, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_9 :
    lm3HiB10a_evBoxOk 2 ⟨127, 131, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_10 :
    lm3HiB10a_evBoxOk 2 ⟨131, 135, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_11 :
    lm3HiB10a_evBoxOk 2 ⟨135, 139, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_12 :
    lm3HiB10a_evBoxOk 2 ⟨139, 143, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_13 :
    lm3HiB10a_evBoxOk 2 ⟨143, 147, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_14 :
    lm3HiB10a_evBoxOk 2 ⟨147, 151, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_15 :
    lm3HiB10a_evBoxOk 2 ⟨151, 155, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_16 :
    lm3HiB10a_evBoxOk 2 ⟨155, 159, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_17 :
    lm3HiB10a_evBoxOk 2 ⟨159, 163, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_18 :
    lm3HiB10a_evBoxOk 2 ⟨163, 167, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_19 :
    lm3HiB10a_evBoxOk 2 ⟨167, 171, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_20 :
    lm3HiB10a_evBoxOk 2 ⟨171, 175, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_21 :
    lm3HiB10a_evBoxOk 2 ⟨175, 179, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_22 :
    lm3HiB10a_evBoxOk 2 ⟨179, 183, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_23 :
    lm3HiB10a_evBoxOk 2 ⟨183, 187, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_24 :
    lm3HiB10a_evBoxOk 2 ⟨187, 191, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_25 :
    lm3HiB10a_evBoxOk 2 ⟨191, 199, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_26 :
    lm3HiB10a_evBoxOk 2 ⟨199, 207, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_27 :
    lm3HiB10a_evBoxOk 2 ⟨207, 215, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_28 :
    lm3HiB10a_evBoxOk 2 ⟨215, 223, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_29 :
    lm3HiB10a_evBoxOk 2 ⟨223, 231, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_30 :
    lm3HiB10a_evBoxOk 2 ⟨231, 239, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_31 :
    lm3HiB10a_evBoxOk 2 ⟨239, 247, 32, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_32 :
    lm3HiB10a_evBoxOk 2 ⟨247, 263, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_33 :
    lm3HiB10a_evBoxOk 2 ⟨263, 279, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_34 :
    lm3HiB10a_evBoxOk 2 ⟨279, 295, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_35 :
    lm3HiB10a_evBoxOk 2 ⟨295, 311, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_36 :
    lm3HiB10a_evBoxOk 2 ⟨311, 327, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_37 :
    lm3HiB10a_evBoxOk 2 ⟨327, 343, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_38 :
    lm3HiB10a_evBoxOk 2 ⟨343, 359, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_39 :
    lm3HiB10a_evBoxOk 2 ⟨359, 391, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_40 :
    lm3HiB10a_evBoxOk 2 ⟨391, 423, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_41 :
    lm3HiB10a_evBoxOk 2 ⟨423, 455, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_42 :
    lm3HiB10a_evBoxOk 2 ⟨455, 487, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_43 :
    lm3HiB10a_evBoxOk 2 ⟨487, 519, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_44 :
    lm3HiB10a_evBoxOk 2 ⟨519, 551, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_45 :
    lm3HiB10a_evBoxOk 2 ⟨551, 583, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_46 :
    lm3HiB10a_evBoxOk 2 ⟨583, 615, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_47 :
    lm3HiB10a_evBoxOk 2 ⟨615, 679, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_48 :
    lm3HiB10a_evBoxOk 2 ⟨679, 743, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_49 :
    lm3HiB10a_evBoxOk 2 ⟨743, 807, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_50 :
    lm3HiB10a_evBoxOk 2 ⟨807, 871, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_51 :
    lm3HiB10a_evBoxOk 2 ⟨871, 935, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev2_52 :
    lm3HiB10a_evBoxOk 2 ⟨935, 1024, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB10a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_m11 lm3HiB10a_m12 lm3HiB10a_m22
      lm3HiB10a_m11Col lm3HiB10a_m12Col lm3HiB10a_m22Col
      lm3HiB10a_hsI lm3HiB10a_hσI lm3HiB10a_heI
      2 32 1 3 1 lm3HiB10a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev2_52 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
