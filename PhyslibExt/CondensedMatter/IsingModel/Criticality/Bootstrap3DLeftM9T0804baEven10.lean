/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804baCore

/-!
# Mixed Even Chunk 10 for `[0.5165,0.51675]x[1.398,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..20]` for `m9t08_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04ba_ev20_0 :
    m9t08_04ba_evBoxOk 20 ⟨168, 169, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_1 :
    m9t08_04ba_evBoxOk 20 ⟨169, 170, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_2 :
    m9t08_04ba_evBoxOk 20 ⟨170, 171, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_3 :
    m9t08_04ba_evBoxOk 20 ⟨171, 172, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_4 :
    m9t08_04ba_evBoxOk 20 ⟨172, 173, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_5 :
    m9t08_04ba_evBoxOk 20 ⟨173, 174, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_6 :
    m9t08_04ba_evBoxOk 20 ⟨174, 175, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_7 :
    m9t08_04ba_evBoxOk 20 ⟨175, 176, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_8 :
    m9t08_04ba_evBoxOk 20 ⟨176, 177, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_9 :
    m9t08_04ba_evBoxOk 20 ⟨177, 178, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_10 :
    m9t08_04ba_evBoxOk 20 ⟨178, 179, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_11 :
    m9t08_04ba_evBoxOk 20 ⟨179, 181, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_12 :
    m9t08_04ba_evBoxOk 20 ⟨181, 183, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_13 :
    m9t08_04ba_evBoxOk 20 ⟨183, 185, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_14 :
    m9t08_04ba_evBoxOk 20 ⟨185, 187, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_15 :
    m9t08_04ba_evBoxOk 20 ⟨187, 189, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_16 :
    m9t08_04ba_evBoxOk 20 ⟨189, 191, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_17 :
    m9t08_04ba_evBoxOk 20 ⟨191, 193, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_18 :
    m9t08_04ba_evBoxOk 20 ⟨193, 195, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_19 :
    m9t08_04ba_evBoxOk 20 ⟨195, 199, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_20 :
    m9t08_04ba_evBoxOk 20 ⟨199, 203, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_21 :
    m9t08_04ba_evBoxOk 20 ⟨203, 207, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_22 :
    m9t08_04ba_evBoxOk 20 ⟨207, 211, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_23 :
    m9t08_04ba_evBoxOk 20 ⟨211, 215, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_24 :
    m9t08_04ba_evBoxOk 20 ⟨215, 219, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_25 :
    m9t08_04ba_evBoxOk 20 ⟨219, 223, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_26 :
    m9t08_04ba_evBoxOk 20 ⟨223, 227, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_27 :
    m9t08_04ba_evBoxOk 20 ⟨227, 231, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_28 :
    m9t08_04ba_evBoxOk 20 ⟨231, 235, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_29 :
    m9t08_04ba_evBoxOk 20 ⟨235, 239, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_30 :
    m9t08_04ba_evBoxOk 20 ⟨239, 243, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_31 :
    m9t08_04ba_evBoxOk 20 ⟨243, 247, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_32 :
    m9t08_04ba_evBoxOk 20 ⟨247, 251, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_33 :
    m9t08_04ba_evBoxOk 20 ⟨251, 255, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_34 :
    m9t08_04ba_evBoxOk 20 ⟨255, 259, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_35 :
    m9t08_04ba_evBoxOk 20 ⟨259, 263, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_36 :
    m9t08_04ba_evBoxOk 20 ⟨263, 267, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_37 :
    m9t08_04ba_evBoxOk 20 ⟨267, 275, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_38 :
    m9t08_04ba_evBoxOk 20 ⟨275, 283, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_39 :
    m9t08_04ba_evBoxOk 20 ⟨283, 291, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_40 :
    m9t08_04ba_evBoxOk 20 ⟨291, 299, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_41 :
    m9t08_04ba_evBoxOk 20 ⟨299, 307, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_42 :
    m9t08_04ba_evBoxOk 20 ⟨307, 315, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_43 :
    m9t08_04ba_evBoxOk 20 ⟨315, 323, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_44 :
    m9t08_04ba_evBoxOk 20 ⟨323, 331, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_45 :
    m9t08_04ba_evBoxOk 20 ⟨331, 339, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_46 :
    m9t08_04ba_evBoxOk 20 ⟨339, 347, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_47 :
    m9t08_04ba_evBoxOk 20 ⟨347, 355, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_48 :
    m9t08_04ba_evBoxOk 20 ⟨355, 363, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_49 :
    m9t08_04ba_evBoxOk 20 ⟨363, 371, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_50 :
    m9t08_04ba_evBoxOk 20 ⟨371, 379, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_51 :
    m9t08_04ba_evBoxOk 20 ⟨379, 387, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_52 :
    m9t08_04ba_evBoxOk 20 ⟨387, 395, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_53 :
    m9t08_04ba_evBoxOk 20 ⟨395, 403, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_54 :
    m9t08_04ba_evBoxOk 20 ⟨403, 411, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_55 :
    m9t08_04ba_evBoxOk 20 ⟨411, 419, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_56 :
    m9t08_04ba_evBoxOk 20 ⟨419, 427, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_57 :
    m9t08_04ba_evBoxOk 20 ⟨427, 435, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_58 :
    m9t08_04ba_evBoxOk 20 ⟨435, 443, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_59 :
    m9t08_04ba_evBoxOk 20 ⟨443, 451, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_60 :
    m9t08_04ba_evBoxOk 20 ⟨451, 467, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04ba_ev20_61 :
    m9t08_04ba_evBoxOk 20 ⟨467, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08_04ba_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04ba_m11 m9t08_04ba_m12 m9t08_04ba_m22
      m9t08_04ba_m11Col m9t08_04ba_m12Col m9t08_04ba_m22Col
      m9t08_04ba_hsI m9t08_04ba_hσI m9t08_04ba_heI
      20 60 1 21 1 m9t08_04ba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04ba_ev20_61 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
