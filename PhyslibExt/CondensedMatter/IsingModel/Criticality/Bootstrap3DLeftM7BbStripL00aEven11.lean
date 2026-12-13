/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Even Chunk 11 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..22]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_ev22_0 :
    m7bbsl_00a_evBoxOk 22 ⟨92, 93, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_1 :
    m7bbsl_00a_evBoxOk 22 ⟨93, 94, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_2 :
    m7bbsl_00a_evBoxOk 22 ⟨94, 95, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_3 :
    m7bbsl_00a_evBoxOk 22 ⟨95, 97, 4, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_4 :
    m7bbsl_00a_evBoxOk 22 ⟨97, 99, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_5 :
    m7bbsl_00a_evBoxOk 22 ⟨99, 101, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_6 :
    m7bbsl_00a_evBoxOk 22 ⟨101, 103, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_7 :
    m7bbsl_00a_evBoxOk 22 ⟨103, 105, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_8 :
    m7bbsl_00a_evBoxOk 22 ⟨105, 107, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_9 :
    m7bbsl_00a_evBoxOk 22 ⟨107, 109, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_10 :
    m7bbsl_00a_evBoxOk 22 ⟨109, 111, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_11 :
    m7bbsl_00a_evBoxOk 22 ⟨111, 113, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_12 :
    m7bbsl_00a_evBoxOk 22 ⟨113, 115, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_13 :
    m7bbsl_00a_evBoxOk 22 ⟨115, 117, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_14 :
    m7bbsl_00a_evBoxOk 22 ⟨117, 119, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_15 :
    m7bbsl_00a_evBoxOk 22 ⟨119, 121, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_16 :
    m7bbsl_00a_evBoxOk 22 ⟨121, 123, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_17 :
    m7bbsl_00a_evBoxOk 22 ⟨123, 125, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_18 :
    m7bbsl_00a_evBoxOk 22 ⟨125, 127, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_19 :
    m7bbsl_00a_evBoxOk 22 ⟨127, 129, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_20 :
    m7bbsl_00a_evBoxOk 22 ⟨129, 131, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_21 :
    m7bbsl_00a_evBoxOk 22 ⟨131, 133, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_22 :
    m7bbsl_00a_evBoxOk 22 ⟨133, 135, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_23 :
    m7bbsl_00a_evBoxOk 22 ⟨135, 137, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_24 :
    m7bbsl_00a_evBoxOk 22 ⟨137, 139, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_25 :
    m7bbsl_00a_evBoxOk 22 ⟨139, 141, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_26 :
    m7bbsl_00a_evBoxOk 22 ⟨141, 143, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_27 :
    m7bbsl_00a_evBoxOk 22 ⟨143, 145, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_28 :
    m7bbsl_00a_evBoxOk 22 ⟨145, 147, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_29 :
    m7bbsl_00a_evBoxOk 22 ⟨147, 149, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_30 :
    m7bbsl_00a_evBoxOk 22 ⟨149, 151, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_31 :
    m7bbsl_00a_evBoxOk 22 ⟨151, 153, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_32 :
    m7bbsl_00a_evBoxOk 22 ⟨153, 155, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_33 :
    m7bbsl_00a_evBoxOk 22 ⟨155, 157, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_34 :
    m7bbsl_00a_evBoxOk 22 ⟨157, 159, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_35 :
    m7bbsl_00a_evBoxOk 22 ⟨159, 161, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_36 :
    m7bbsl_00a_evBoxOk 22 ⟨161, 163, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_37 :
    m7bbsl_00a_evBoxOk 22 ⟨163, 165, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_38 :
    m7bbsl_00a_evBoxOk 22 ⟨165, 167, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_39 :
    m7bbsl_00a_evBoxOk 22 ⟨167, 169, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_40 :
    m7bbsl_00a_evBoxOk 22 ⟨169, 171, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_41 :
    m7bbsl_00a_evBoxOk 22 ⟨171, 173, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_42 :
    m7bbsl_00a_evBoxOk 22 ⟨173, 175, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_43 :
    m7bbsl_00a_evBoxOk 22 ⟨175, 177, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_44 :
    m7bbsl_00a_evBoxOk 22 ⟨177, 179, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_45 :
    m7bbsl_00a_evBoxOk 22 ⟨179, 181, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_46 :
    m7bbsl_00a_evBoxOk 22 ⟨181, 183, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_47 :
    m7bbsl_00a_evBoxOk 22 ⟨183, 185, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_48 :
    m7bbsl_00a_evBoxOk 22 ⟨185, 187, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_49 :
    m7bbsl_00a_evBoxOk 22 ⟨187, 191, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev22_50 :
    m7bbsl_00a_evBoxOk 22 ⟨191, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_ev22_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      22 48 1 23 1 m7bbsl_00a_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev22_50 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
