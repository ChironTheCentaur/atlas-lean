/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bCore

/-!
# Mixed Even Chunk 8 for `[0.5165,0.517]x[1.3855,1.386]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `m9t01u_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01u_03b_ev16_0 :
    m9t01u_03b_evBoxOk 16 ⟨136, 137, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_1 :
    m9t01u_03b_evBoxOk 16 ⟨137, 139, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_2 :
    m9t01u_03b_evBoxOk 16 ⟨139, 141, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_3 :
    m9t01u_03b_evBoxOk 16 ⟨141, 143, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_4 :
    m9t01u_03b_evBoxOk 16 ⟨143, 145, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_5 :
    m9t01u_03b_evBoxOk 16 ⟨145, 147, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_6 :
    m9t01u_03b_evBoxOk 16 ⟨147, 149, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_7 :
    m9t01u_03b_evBoxOk 16 ⟨149, 151, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_8 :
    m9t01u_03b_evBoxOk 16 ⟨151, 153, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_9 :
    m9t01u_03b_evBoxOk 16 ⟨153, 155, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_10 :
    m9t01u_03b_evBoxOk 16 ⟨155, 157, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_11 :
    m9t01u_03b_evBoxOk 16 ⟨157, 159, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_12 :
    m9t01u_03b_evBoxOk 16 ⟨159, 161, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_13 :
    m9t01u_03b_evBoxOk 16 ⟨161, 163, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_14 :
    m9t01u_03b_evBoxOk 16 ⟨163, 165, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_15 :
    m9t01u_03b_evBoxOk 16 ⟨165, 167, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_16 :
    m9t01u_03b_evBoxOk 16 ⟨167, 169, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_17 :
    m9t01u_03b_evBoxOk 16 ⟨169, 171, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_18 :
    m9t01u_03b_evBoxOk 16 ⟨171, 173, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_19 :
    m9t01u_03b_evBoxOk 16 ⟨173, 177, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_20 :
    m9t01u_03b_evBoxOk 16 ⟨177, 181, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_21 :
    m9t01u_03b_evBoxOk 16 ⟨181, 185, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_22 :
    m9t01u_03b_evBoxOk 16 ⟨185, 189, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_23 :
    m9t01u_03b_evBoxOk 16 ⟨189, 193, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_24 :
    m9t01u_03b_evBoxOk 16 ⟨193, 197, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_25 :
    m9t01u_03b_evBoxOk 16 ⟨197, 201, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_26 :
    m9t01u_03b_evBoxOk 16 ⟨201, 205, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_27 :
    m9t01u_03b_evBoxOk 16 ⟨205, 209, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_28 :
    m9t01u_03b_evBoxOk 16 ⟨209, 213, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_29 :
    m9t01u_03b_evBoxOk 16 ⟨213, 217, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_30 :
    m9t01u_03b_evBoxOk 16 ⟨217, 221, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_31 :
    m9t01u_03b_evBoxOk 16 ⟨221, 225, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_32 :
    m9t01u_03b_evBoxOk 16 ⟨225, 229, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_33 :
    m9t01u_03b_evBoxOk 16 ⟨229, 233, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_34 :
    m9t01u_03b_evBoxOk 16 ⟨233, 237, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_35 :
    m9t01u_03b_evBoxOk 16 ⟨237, 241, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_36 :
    m9t01u_03b_evBoxOk 16 ⟨241, 245, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_37 :
    m9t01u_03b_evBoxOk 16 ⟨245, 249, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_38 :
    m9t01u_03b_evBoxOk 16 ⟨249, 253, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_39 :
    m9t01u_03b_evBoxOk 16 ⟨253, 257, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_40 :
    m9t01u_03b_evBoxOk 16 ⟨257, 261, 8, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_41 :
    m9t01u_03b_evBoxOk 16 ⟨261, 265, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_42 :
    m9t01u_03b_evBoxOk 16 ⟨265, 269, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_43 :
    m9t01u_03b_evBoxOk 16 ⟨269, 273, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_44 :
    m9t01u_03b_evBoxOk 16 ⟨273, 277, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_45 :
    m9t01u_03b_evBoxOk 16 ⟨277, 281, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_46 :
    m9t01u_03b_evBoxOk 16 ⟨281, 285, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_47 :
    m9t01u_03b_evBoxOk 16 ⟨285, 289, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_48 :
    m9t01u_03b_evBoxOk 16 ⟨289, 293, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_49 :
    m9t01u_03b_evBoxOk 16 ⟨293, 297, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_50 :
    m9t01u_03b_evBoxOk 16 ⟨297, 301, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_51 :
    m9t01u_03b_evBoxOk 16 ⟨301, 305, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_52 :
    m9t01u_03b_evBoxOk 16 ⟨305, 313, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_53 :
    m9t01u_03b_evBoxOk 16 ⟨313, 321, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_54 :
    m9t01u_03b_evBoxOk 16 ⟨321, 329, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_55 :
    m9t01u_03b_evBoxOk 16 ⟨329, 337, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_56 :
    m9t01u_03b_evBoxOk 16 ⟨337, 345, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_57 :
    m9t01u_03b_evBoxOk 16 ⟨345, 353, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_58 :
    m9t01u_03b_evBoxOk 16 ⟨353, 361, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_59 :
    m9t01u_03b_evBoxOk 16 ⟨361, 369, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_60 :
    m9t01u_03b_evBoxOk 16 ⟨738, 753, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev16_61 :
    m9t01u_03b_evBoxOk 16 ⟨753, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t01u_03b_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      16 48 1 17 1 m9t01u_03b_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev16_61 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
