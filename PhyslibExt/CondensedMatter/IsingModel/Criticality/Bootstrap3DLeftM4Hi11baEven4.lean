/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11baCore

/-!
# Mixed Even Chunk 4 for `[0.5085,0.509]x[1.26625,1.268125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m4hi_11ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11ba_ev8_0 :
    m4hi_11ba_evBoxOk 8 ⟨72, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_1 :
    m4hi_11ba_evBoxOk 8 ⟨73, 74, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_2 :
    m4hi_11ba_evBoxOk 8 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_3 :
    m4hi_11ba_evBoxOk 8 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_4 :
    m4hi_11ba_evBoxOk 8 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_5 :
    m4hi_11ba_evBoxOk 8 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_6 :
    m4hi_11ba_evBoxOk 8 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_7 :
    m4hi_11ba_evBoxOk 8 ⟨79, 80, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_8 :
    m4hi_11ba_evBoxOk 8 ⟨80, 81, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_9 :
    m4hi_11ba_evBoxOk 8 ⟨162, 163, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_10 :
    m4hi_11ba_evBoxOk 8 ⟨163, 164, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_11 :
    m4hi_11ba_evBoxOk 8 ⟨164, 165, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_12 :
    m4hi_11ba_evBoxOk 8 ⟨165, 166, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_13 :
    m4hi_11ba_evBoxOk 8 ⟨166, 167, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_14 :
    m4hi_11ba_evBoxOk 8 ⟨167, 168, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_15 :
    m4hi_11ba_evBoxOk 8 ⟨168, 169, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_16 :
    m4hi_11ba_evBoxOk 8 ⟨169, 170, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_17 :
    m4hi_11ba_evBoxOk 8 ⟨170, 171, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_18 :
    m4hi_11ba_evBoxOk 8 ⟨171, 173, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_19 :
    m4hi_11ba_evBoxOk 8 ⟨173, 175, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_20 :
    m4hi_11ba_evBoxOk 8 ⟨175, 177, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_21 :
    m4hi_11ba_evBoxOk 8 ⟨177, 179, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_22 :
    m4hi_11ba_evBoxOk 8 ⟨179, 181, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_23 :
    m4hi_11ba_evBoxOk 8 ⟨181, 183, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_24 :
    m4hi_11ba_evBoxOk 8 ⟨183, 185, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_25 :
    m4hi_11ba_evBoxOk 8 ⟨185, 189, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_26 :
    m4hi_11ba_evBoxOk 8 ⟨189, 193, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_27 :
    m4hi_11ba_evBoxOk 8 ⟨193, 197, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_28 :
    m4hi_11ba_evBoxOk 8 ⟨197, 201, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_29 :
    m4hi_11ba_evBoxOk 8 ⟨201, 205, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_30 :
    m4hi_11ba_evBoxOk 8 ⟨205, 209, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_31 :
    m4hi_11ba_evBoxOk 8 ⟨209, 213, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_32 :
    m4hi_11ba_evBoxOk 8 ⟨213, 217, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_33 :
    m4hi_11ba_evBoxOk 8 ⟨217, 221, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_34 :
    m4hi_11ba_evBoxOk 8 ⟨221, 225, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_35 :
    m4hi_11ba_evBoxOk 8 ⟨225, 233, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_36 :
    m4hi_11ba_evBoxOk 8 ⟨233, 241, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_37 :
    m4hi_11ba_evBoxOk 8 ⟨241, 249, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_38 :
    m4hi_11ba_evBoxOk 8 ⟨249, 257, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_39 :
    m4hi_11ba_evBoxOk 8 ⟨257, 265, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_40 :
    m4hi_11ba_evBoxOk 8 ⟨265, 273, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_41 :
    m4hi_11ba_evBoxOk 8 ⟨273, 281, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_42 :
    m4hi_11ba_evBoxOk 8 ⟨281, 289, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_43 :
    m4hi_11ba_evBoxOk 8 ⟨289, 297, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_44 :
    m4hi_11ba_evBoxOk 8 ⟨297, 305, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_45 :
    m4hi_11ba_evBoxOk 8 ⟨305, 313, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_46 :
    m4hi_11ba_evBoxOk 8 ⟨313, 321, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_47 :
    m4hi_11ba_evBoxOk 8 ⟨321, 329, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_48 :
    m4hi_11ba_evBoxOk 8 ⟨329, 337, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_49 :
    m4hi_11ba_evBoxOk 8 ⟨337, 353, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_50 :
    m4hi_11ba_evBoxOk 8 ⟨353, 369, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_51 :
    m4hi_11ba_evBoxOk 8 ⟨369, 385, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_52 :
    m4hi_11ba_evBoxOk 8 ⟨385, 401, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_53 :
    m4hi_11ba_evBoxOk 8 ⟨401, 417, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_54 :
    m4hi_11ba_evBoxOk 8 ⟨417, 433, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_55 :
    m4hi_11ba_evBoxOk 8 ⟨433, 449, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_56 :
    m4hi_11ba_evBoxOk 8 ⟨449, 465, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_57 :
    m4hi_11ba_evBoxOk 8 ⟨465, 481, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_58 :
    m4hi_11ba_evBoxOk 8 ⟨481, 497, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_59 :
    m4hi_11ba_evBoxOk 8 ⟨497, 513, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_60 :
    m4hi_11ba_evBoxOk 8 ⟨513, 529, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_61 :
    m4hi_11ba_evBoxOk 8 ⟨529, 545, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_62 :
    m4hi_11ba_evBoxOk 8 ⟨545, 561, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_63 :
    m4hi_11ba_evBoxOk 8 ⟨561, 577, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_64 :
    m4hi_11ba_evBoxOk 8 ⟨577, 593, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_65 :
    m4hi_11ba_evBoxOk 8 ⟨593, 625, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev8_66 :
    m4hi_11ba_evBoxOk 8 ⟨625, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4hi_11ba_ev8_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      8 40 1 9 1 m4hi_11ba_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev8_66 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
