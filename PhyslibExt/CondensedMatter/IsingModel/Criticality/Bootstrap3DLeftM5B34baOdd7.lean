/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B34baCore

/-!
# Mixed Odd Chunk 7 for `[0.5105,0.51125]x[1.3225,1.325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m5b_34ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_34ba_od7_0 :
    m5b_34ba_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_1 :
    m5b_34ba_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_2 :
    m5b_34ba_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_3 :
    m5b_34ba_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_4 :
    m5b_34ba_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_5 :
    m5b_34ba_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_6 :
    m5b_34ba_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_7 :
    m5b_34ba_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_8 :
    m5b_34ba_odBoxOk 7
      ⟨137, 138, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_9 :
    m5b_34ba_odBoxOk 7
      ⟨138, 139, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_10 :
    m5b_34ba_odBoxOk 7
      ⟨139, 140, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_11 :
    m5b_34ba_odBoxOk 7
      ⟨140, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_12 :
    m5b_34ba_odBoxOk 7
      ⟨141, 142, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_13 :
    m5b_34ba_odBoxOk 7
      ⟨142, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_14 :
    m5b_34ba_odBoxOk 7
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_15 :
    m5b_34ba_odBoxOk 7
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_16 :
    m5b_34ba_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_17 :
    m5b_34ba_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_18 :
    m5b_34ba_odBoxOk 7
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_19 :
    m5b_34ba_odBoxOk 7
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_20 :
    m5b_34ba_odBoxOk 7
      ⟨149, 151, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_21 :
    m5b_34ba_odBoxOk 7
      ⟨151, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_22 :
    m5b_34ba_odBoxOk 7
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_23 :
    m5b_34ba_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_24 :
    m5b_34ba_odBoxOk 7
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_25 :
    m5b_34ba_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_26 :
    m5b_34ba_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_27 :
    m5b_34ba_odBoxOk 7
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_28 :
    m5b_34ba_odBoxOk 7
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_29 :
    m5b_34ba_odBoxOk 7
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_30 :
    m5b_34ba_odBoxOk 7
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_31 :
    m5b_34ba_odBoxOk 7
      ⟨171, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_32 :
    m5b_34ba_odBoxOk 7
      ⟨175, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_33 :
    m5b_34ba_odBoxOk 7
      ⟨179, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_34 :
    m5b_34ba_odBoxOk 7
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_35 :
    m5b_34ba_odBoxOk 7
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_36 :
    m5b_34ba_odBoxOk 7
      ⟨191, 195, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_37 :
    m5b_34ba_odBoxOk 7
      ⟨195, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_38 :
    m5b_34ba_odBoxOk 7
      ⟨199, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_39 :
    m5b_34ba_odBoxOk 7
      ⟨203, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_40 :
    m5b_34ba_odBoxOk 7
      ⟨207, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_41 :
    m5b_34ba_odBoxOk 7
      ⟨211, 219, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_42 :
    m5b_34ba_odBoxOk 7
      ⟨219, 227, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_43 :
    m5b_34ba_odBoxOk 7
      ⟨227, 235, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_44 :
    m5b_34ba_odBoxOk 7
      ⟨235, 243, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_45 :
    m5b_34ba_odBoxOk 7
      ⟨243, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_46 :
    m5b_34ba_odBoxOk 7
      ⟨251, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_47 :
    m5b_34ba_odBoxOk 7
      ⟨259, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_48 :
    m5b_34ba_odBoxOk 7
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_49 :
    m5b_34ba_odBoxOk 7
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_50 :
    m5b_34ba_odBoxOk 7
      ⟨283, 291, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_51 :
    m5b_34ba_odBoxOk 7
      ⟨291, 307, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_52 :
    m5b_34ba_odBoxOk 7
      ⟨307, 323, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_53 :
    m5b_34ba_odBoxOk 7
      ⟨323, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_54 :
    m5b_34ba_odBoxOk 7
      ⟨339, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_55 :
    m5b_34ba_odBoxOk 7
      ⟨355, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_56 :
    m5b_34ba_odBoxOk 7
      ⟨371, 387, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_57 :
    m5b_34ba_odBoxOk 7
      ⟨387, 403, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_58 :
    m5b_34ba_odBoxOk 7
      ⟨403, 419, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_59 :
    m5b_34ba_odBoxOk 7
      ⟨419, 435, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_60 :
    m5b_34ba_odBoxOk 7
      ⟨435, 451, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_61 :
    m5b_34ba_odBoxOk 7
      ⟨451, 467, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_62 :
    m5b_34ba_odBoxOk 7
      ⟨467, 499, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_63 :
    m5b_34ba_odBoxOk 7
      ⟨499, 531, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_64 :
    m5b_34ba_odBoxOk 7
      ⟨531, 563, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_65 :
    m5b_34ba_odBoxOk 7
      ⟨563, 595, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_66 :
    m5b_34ba_odBoxOk 7
      ⟨595, 627, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_67 :
    m5b_34ba_odBoxOk 7
      ⟨627, 659, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_68 :
    m5b_34ba_odBoxOk 7
      ⟨659, 691, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_69 :
    m5b_34ba_odBoxOk 7
      ⟨691, 723, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od7_70 :
    m5b_34ba_odBoxOk 7
      ⟨723, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_34ba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34ba_pPos m5b_34ba_pNeg m5b_34ba_pPosCol m5b_34ba_pNegCol
      2042 2045 5290 5300 4000 7
      48 1 8 1 m5b_34ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od7_70 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
