/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806baCore

/-!
# Mixed Even Chunk 9 for `[0.5165,0.51675]x[1.399,1.3995]` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..18]` for `m9t08_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06ba_ev18_0 :
    m9t08_06ba_evBoxOk 18 ⟨152, 153, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_1 :
    m9t08_06ba_evBoxOk 18 ⟨153, 154, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_2 :
    m9t08_06ba_evBoxOk 18 ⟨154, 155, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_3 :
    m9t08_06ba_evBoxOk 18 ⟨155, 156, 8, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_4 :
    m9t08_06ba_evBoxOk 18 ⟨156, 157, 8, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_5 :
    m9t08_06ba_evBoxOk 18 ⟨157, 158, 8, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_6 :
    m9t08_06ba_evBoxOk 18 ⟨158, 159, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_7 :
    m9t08_06ba_evBoxOk 18 ⟨159, 160, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_8 :
    m9t08_06ba_evBoxOk 18 ⟨160, 161, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_9 :
    m9t08_06ba_evBoxOk 18 ⟨161, 162, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_10 :
    m9t08_06ba_evBoxOk 18 ⟨162, 163, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_11 :
    m9t08_06ba_evBoxOk 18 ⟨163, 164, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_12 :
    m9t08_06ba_evBoxOk 18 ⟨164, 165, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_13 :
    m9t08_06ba_evBoxOk 18 ⟨165, 167, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_14 :
    m9t08_06ba_evBoxOk 18 ⟨167, 169, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_15 :
    m9t08_06ba_evBoxOk 18 ⟨169, 171, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_16 :
    m9t08_06ba_evBoxOk 18 ⟨171, 173, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_17 :
    m9t08_06ba_evBoxOk 18 ⟨173, 175, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_18 :
    m9t08_06ba_evBoxOk 18 ⟨175, 177, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_19 :
    m9t08_06ba_evBoxOk 18 ⟨177, 179, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_20 :
    m9t08_06ba_evBoxOk 18 ⟨179, 181, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_21 :
    m9t08_06ba_evBoxOk 18 ⟨181, 183, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_22 :
    m9t08_06ba_evBoxOk 18 ⟨183, 187, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_23 :
    m9t08_06ba_evBoxOk 18 ⟨187, 191, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_24 :
    m9t08_06ba_evBoxOk 18 ⟨191, 195, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_25 :
    m9t08_06ba_evBoxOk 18 ⟨195, 199, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_26 :
    m9t08_06ba_evBoxOk 18 ⟨199, 203, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_27 :
    m9t08_06ba_evBoxOk 18 ⟨203, 207, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_28 :
    m9t08_06ba_evBoxOk 18 ⟨207, 211, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_29 :
    m9t08_06ba_evBoxOk 18 ⟨211, 215, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_30 :
    m9t08_06ba_evBoxOk 18 ⟨215, 219, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_31 :
    m9t08_06ba_evBoxOk 18 ⟨219, 223, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_32 :
    m9t08_06ba_evBoxOk 18 ⟨223, 227, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_33 :
    m9t08_06ba_evBoxOk 18 ⟨227, 231, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_34 :
    m9t08_06ba_evBoxOk 18 ⟨231, 235, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_35 :
    m9t08_06ba_evBoxOk 18 ⟨235, 239, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_36 :
    m9t08_06ba_evBoxOk 18 ⟨239, 243, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_37 :
    m9t08_06ba_evBoxOk 18 ⟨243, 247, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_38 :
    m9t08_06ba_evBoxOk 18 ⟨247, 251, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_39 :
    m9t08_06ba_evBoxOk 18 ⟨251, 255, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_40 :
    m9t08_06ba_evBoxOk 18 ⟨255, 259, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_41 :
    m9t08_06ba_evBoxOk 18 ⟨259, 263, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_42 :
    m9t08_06ba_evBoxOk 18 ⟨263, 267, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_43 :
    m9t08_06ba_evBoxOk 18 ⟨267, 271, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_44 :
    m9t08_06ba_evBoxOk 18 ⟨271, 279, 8, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_45 :
    m9t08_06ba_evBoxOk 18 ⟨279, 287, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_46 :
    m9t08_06ba_evBoxOk 18 ⟨287, 295, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_47 :
    m9t08_06ba_evBoxOk 18 ⟨295, 303, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_48 :
    m9t08_06ba_evBoxOk 18 ⟨303, 311, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_49 :
    m9t08_06ba_evBoxOk 18 ⟨311, 319, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_50 :
    m9t08_06ba_evBoxOk 18 ⟨319, 327, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_51 :
    m9t08_06ba_evBoxOk 18 ⟨327, 335, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_52 :
    m9t08_06ba_evBoxOk 18 ⟨335, 343, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_53 :
    m9t08_06ba_evBoxOk 18 ⟨343, 351, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_54 :
    m9t08_06ba_evBoxOk 18 ⟨351, 359, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_55 :
    m9t08_06ba_evBoxOk 18 ⟨359, 367, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_56 :
    m9t08_06ba_evBoxOk 18 ⟨367, 375, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_57 :
    m9t08_06ba_evBoxOk 18 ⟨375, 383, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_58 :
    m9t08_06ba_evBoxOk 18 ⟨383, 391, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_59 :
    m9t08_06ba_evBoxOk 18 ⟨391, 399, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_60 :
    m9t08_06ba_evBoxOk 18 ⟨399, 407, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_61 :
    m9t08_06ba_evBoxOk 18 ⟨407, 415, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_62 :
    m9t08_06ba_evBoxOk 18 ⟨415, 423, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_63 :
    m9t08_06ba_evBoxOk 18 ⟨423, 431, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_64 :
    m9t08_06ba_evBoxOk 18 ⟨431, 447, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_65 :
    m9t08_06ba_evBoxOk 18 ⟨447, 463, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev18_66 :
    m9t08_06ba_evBoxOk 18 ⟨463, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem m9t08_06ba_ev18_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      18 60 1 19 1 m9t08_06ba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev18_66 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
