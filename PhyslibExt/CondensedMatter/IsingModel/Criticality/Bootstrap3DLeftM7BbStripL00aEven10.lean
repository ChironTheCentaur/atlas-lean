/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Even Chunk 10 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..20]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_ev20_0 :
    m7bbsl_00a_evBoxOk 20 ⟨84, 85, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_1 :
    m7bbsl_00a_evBoxOk 20 ⟨85, 86, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_2 :
    m7bbsl_00a_evBoxOk 20 ⟨86, 87, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_3 :
    m7bbsl_00a_evBoxOk 20 ⟨87, 88, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_4 :
    m7bbsl_00a_evBoxOk 20 ⟨88, 89, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_5 :
    m7bbsl_00a_evBoxOk 20 ⟨89, 90, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_6 :
    m7bbsl_00a_evBoxOk 20 ⟨90, 91, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_7 :
    m7bbsl_00a_evBoxOk 20 ⟨91, 92, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_8 :
    m7bbsl_00a_evBoxOk 20 ⟨92, 93, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_9 :
    m7bbsl_00a_evBoxOk 20 ⟨93, 94, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_10 :
    m7bbsl_00a_evBoxOk 20 ⟨94, 95, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_11 :
    m7bbsl_00a_evBoxOk 20 ⟨95, 96, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_12 :
    m7bbsl_00a_evBoxOk 20 ⟨96, 97, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_13 :
    m7bbsl_00a_evBoxOk 20 ⟨97, 98, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_14 :
    m7bbsl_00a_evBoxOk 20 ⟨98, 99, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_15 :
    m7bbsl_00a_evBoxOk 20 ⟨99, 100, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_16 :
    m7bbsl_00a_evBoxOk 20 ⟨100, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_17 :
    m7bbsl_00a_evBoxOk 20 ⟨101, 102, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_18 :
    m7bbsl_00a_evBoxOk 20 ⟨102, 103, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_19 :
    m7bbsl_00a_evBoxOk 20 ⟨103, 105, 4, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_20 :
    m7bbsl_00a_evBoxOk 20 ⟨105, 107, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_21 :
    m7bbsl_00a_evBoxOk 20 ⟨107, 109, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_22 :
    m7bbsl_00a_evBoxOk 20 ⟨109, 111, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_23 :
    m7bbsl_00a_evBoxOk 20 ⟨111, 113, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_24 :
    m7bbsl_00a_evBoxOk 20 ⟨113, 115, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_25 :
    m7bbsl_00a_evBoxOk 20 ⟨115, 117, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_26 :
    m7bbsl_00a_evBoxOk 20 ⟨117, 119, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_27 :
    m7bbsl_00a_evBoxOk 20 ⟨119, 121, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_28 :
    m7bbsl_00a_evBoxOk 20 ⟨121, 123, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_29 :
    m7bbsl_00a_evBoxOk 20 ⟨123, 125, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_30 :
    m7bbsl_00a_evBoxOk 20 ⟨125, 127, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_31 :
    m7bbsl_00a_evBoxOk 20 ⟨127, 129, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_32 :
    m7bbsl_00a_evBoxOk 20 ⟨129, 131, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_33 :
    m7bbsl_00a_evBoxOk 20 ⟨131, 133, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_34 :
    m7bbsl_00a_evBoxOk 20 ⟨133, 135, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_35 :
    m7bbsl_00a_evBoxOk 20 ⟨135, 137, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_36 :
    m7bbsl_00a_evBoxOk 20 ⟨137, 139, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_37 :
    m7bbsl_00a_evBoxOk 20 ⟨139, 141, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_38 :
    m7bbsl_00a_evBoxOk 20 ⟨141, 143, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_39 :
    m7bbsl_00a_evBoxOk 20 ⟨143, 145, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_40 :
    m7bbsl_00a_evBoxOk 20 ⟨145, 147, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_41 :
    m7bbsl_00a_evBoxOk 20 ⟨147, 149, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_42 :
    m7bbsl_00a_evBoxOk 20 ⟨149, 151, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_43 :
    m7bbsl_00a_evBoxOk 20 ⟨151, 153, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_44 :
    m7bbsl_00a_evBoxOk 20 ⟨153, 155, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_45 :
    m7bbsl_00a_evBoxOk 20 ⟨155, 157, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_46 :
    m7bbsl_00a_evBoxOk 20 ⟨157, 159, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_47 :
    m7bbsl_00a_evBoxOk 20 ⟨159, 161, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_48 :
    m7bbsl_00a_evBoxOk 20 ⟨161, 163, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_49 :
    m7bbsl_00a_evBoxOk 20 ⟨163, 165, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_50 :
    m7bbsl_00a_evBoxOk 20 ⟨165, 167, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_51 :
    m7bbsl_00a_evBoxOk 20 ⟨167, 169, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_52 :
    m7bbsl_00a_evBoxOk 20 ⟨169, 171, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_53 :
    m7bbsl_00a_evBoxOk 20 ⟨171, 173, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_54 :
    m7bbsl_00a_evBoxOk 20 ⟨173, 175, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_55 :
    m7bbsl_00a_evBoxOk 20 ⟨175, 179, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_56 :
    m7bbsl_00a_evBoxOk 20 ⟨179, 183, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_57 :
    m7bbsl_00a_evBoxOk 20 ⟨183, 187, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_58 :
    m7bbsl_00a_evBoxOk 20 ⟨374, 379, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev20_59 :
    m7bbsl_00a_evBoxOk 20 ⟨379, 384, 8, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      20 48 1 21 1 m7bbsl_00a_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev20_59 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
