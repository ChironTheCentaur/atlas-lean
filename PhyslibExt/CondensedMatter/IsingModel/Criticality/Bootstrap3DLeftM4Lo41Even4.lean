/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo41Core

/-!
# Mixed Even Chunk 4 for `[0.508,0.509]x[1.2475,1.255]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m4lo_41` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_41_ev8_0 :
    m4lo_41_evBoxOk 8 ⟨72, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_1 :
    m4lo_41_evBoxOk 8 ⟨73, 74, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_2 :
    m4lo_41_evBoxOk 8 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_3 :
    m4lo_41_evBoxOk 8 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_4 :
    m4lo_41_evBoxOk 8 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_5 :
    m4lo_41_evBoxOk 8 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_6 :
    m4lo_41_evBoxOk 8 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_7 :
    m4lo_41_evBoxOk 8 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_8 :
    m4lo_41_evBoxOk 8 ⟨80, 81, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_9 :
    m4lo_41_evBoxOk 8 ⟨162, 163, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_10 :
    m4lo_41_evBoxOk 8 ⟨163, 164, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_11 :
    m4lo_41_evBoxOk 8 ⟨164, 165, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_12 :
    m4lo_41_evBoxOk 8 ⟨165, 166, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_13 :
    m4lo_41_evBoxOk 8 ⟨166, 167, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_14 :
    m4lo_41_evBoxOk 8 ⟨167, 168, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_15 :
    m4lo_41_evBoxOk 8 ⟨168, 169, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_16 :
    m4lo_41_evBoxOk 8 ⟨169, 170, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_17 :
    m4lo_41_evBoxOk 8 ⟨85, 86, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_18 :
    m4lo_41_evBoxOk 8 ⟨86, 87, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_19 :
    m4lo_41_evBoxOk 8 ⟨87, 88, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_20 :
    m4lo_41_evBoxOk 8 ⟨88, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_21 :
    m4lo_41_evBoxOk 8 ⟨89, 90, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_22 :
    m4lo_41_evBoxOk 8 ⟨90, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_23 :
    m4lo_41_evBoxOk 8 ⟨91, 92, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_24 :
    m4lo_41_evBoxOk 8 ⟨46, 47, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_25 :
    m4lo_41_evBoxOk 8 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_26 :
    m4lo_41_evBoxOk 8 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_27 :
    m4lo_41_evBoxOk 8 ⟨49, 50, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_28 :
    m4lo_41_evBoxOk 8 ⟨50, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_29 :
    m4lo_41_evBoxOk 8 ⟨51, 52, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_30 :
    m4lo_41_evBoxOk 8 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_31 :
    m4lo_41_evBoxOk 8 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_32 :
    m4lo_41_evBoxOk 8 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_33 :
    m4lo_41_evBoxOk 8 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_34 :
    m4lo_41_evBoxOk 8 ⟨28, 29, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_35 :
    m4lo_41_evBoxOk 8 ⟨29, 30, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_36 :
    m4lo_41_evBoxOk 8 ⟨30, 31, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_37 :
    m4lo_41_evBoxOk 8 ⟨31, 32, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_38 :
    m4lo_41_evBoxOk 8 ⟨32, 33, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_39 :
    m4lo_41_evBoxOk 8 ⟨33, 34, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_40 :
    m4lo_41_evBoxOk 8 ⟨34, 35, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_41 :
    m4lo_41_evBoxOk 8 ⟨35, 36, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_42 :
    m4lo_41_evBoxOk 8 ⟨36, 37, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_43 :
    m4lo_41_evBoxOk 8 ⟨37, 38, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_44 :
    m4lo_41_evBoxOk 8 ⟨38, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_45 :
    m4lo_41_evBoxOk 8 ⟨39, 40, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_46 :
    m4lo_41_evBoxOk 8 ⟨40, 41, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_47 :
    m4lo_41_evBoxOk 8 ⟨41, 42, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_48 :
    m4lo_41_evBoxOk 8 ⟨21, 22, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_49 :
    m4lo_41_evBoxOk 8 ⟨22, 23, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_50 :
    m4lo_41_evBoxOk 8 ⟨23, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_51 :
    m4lo_41_evBoxOk 8 ⟨24, 25, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_52 :
    m4lo_41_evBoxOk 8 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_53 :
    m4lo_41_evBoxOk 8 ⟨26, 27, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_54 :
    m4lo_41_evBoxOk 8 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_55 :
    m4lo_41_evBoxOk 8 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_56 :
    m4lo_41_evBoxOk 8 ⟨29, 30, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_57 :
    m4lo_41_evBoxOk 8 ⟨30, 31, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_58 :
    m4lo_41_evBoxOk 8 ⟨31, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_59 :
    m4lo_41_evBoxOk 8 ⟨32, 33, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_60 :
    m4lo_41_evBoxOk 8 ⟨33, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_61 :
    m4lo_41_evBoxOk 8 ⟨34, 35, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_62 :
    m4lo_41_evBoxOk 8 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_63 :
    m4lo_41_evBoxOk 8 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_64 :
    m4lo_41_evBoxOk 8 ⟨37, 39, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_41_ev8_65 :
    m4lo_41_evBoxOk 8 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4lo_41_ev8_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_41_m11 m4lo_41_m12 m4lo_41_m22
      m4lo_41_m11Col m4lo_41_m12Col m4lo_41_m22Col
      m4lo_41_hsI m4lo_41_hσI m4lo_41_heI
      8 40 1 9 1 m4lo_41_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_41_ev8_65 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
