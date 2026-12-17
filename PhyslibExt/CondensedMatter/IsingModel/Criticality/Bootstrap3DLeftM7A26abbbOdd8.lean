/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A26abbbCore

/-!
# Mixed Odd Chunk 8 for `[0.514625,0.515]x[1.24125,1.2425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7a_26abbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_26abbb_od8_0 :
    m7a_26abbb_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_1 :
    m7a_26abbb_odBoxOk 8
      ⟨73, 74, 8, 39, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_2 :
    m7a_26abbb_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_3 :
    m7a_26abbb_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_4 :
    m7a_26abbb_odBoxOk 8
      ⟨150, 151, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_5 :
    m7a_26abbb_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_6 :
    m7a_26abbb_odBoxOk 8
      ⟨152, 153, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_7 :
    m7a_26abbb_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_8 :
    m7a_26abbb_odBoxOk 8
      ⟨154, 155, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_9 :
    m7a_26abbb_odBoxOk 8
      ⟨155, 156, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_10 :
    m7a_26abbb_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_11 :
    m7a_26abbb_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_12 :
    m7a_26abbb_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_13 :
    m7a_26abbb_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_14 :
    m7a_26abbb_odBoxOk 8
      ⟨158, 159, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_15 :
    m7a_26abbb_odBoxOk 8
      ⟨159, 160, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_16 :
    m7a_26abbb_odBoxOk 8
      ⟨160, 161, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_17 :
    m7a_26abbb_odBoxOk 8
      ⟨161, 162, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_18 :
    m7a_26abbb_odBoxOk 8
      ⟨162, 163, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_19 :
    m7a_26abbb_odBoxOk 8
      ⟨163, 164, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_20 :
    m7a_26abbb_odBoxOk 8
      ⟨164, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_21 :
    m7a_26abbb_odBoxOk 8
      ⟨165, 166, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_22 :
    m7a_26abbb_odBoxOk 8
      ⟨166, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_23 :
    m7a_26abbb_odBoxOk 8
      ⟨167, 168, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_24 :
    m7a_26abbb_odBoxOk 8
      ⟨168, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_25 :
    m7a_26abbb_odBoxOk 8
      ⟨169, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_26 :
    m7a_26abbb_odBoxOk 8
      ⟨171, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_27 :
    m7a_26abbb_odBoxOk 8
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_28 :
    m7a_26abbb_odBoxOk 8
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_29 :
    m7a_26abbb_odBoxOk 8
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_30 :
    m7a_26abbb_odBoxOk 8
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_31 :
    m7a_26abbb_odBoxOk 8
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_32 :
    m7a_26abbb_odBoxOk 8
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_33 :
    m7a_26abbb_odBoxOk 8
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_34 :
    m7a_26abbb_odBoxOk 8
      ⟨187, 191, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_35 :
    m7a_26abbb_odBoxOk 8
      ⟨191, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_36 :
    m7a_26abbb_odBoxOk 8
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_37 :
    m7a_26abbb_odBoxOk 8
      ⟨199, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_38 :
    m7a_26abbb_odBoxOk 8
      ⟨203, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_39 :
    m7a_26abbb_odBoxOk 8
      ⟨207, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_40 :
    m7a_26abbb_odBoxOk 8
      ⟨211, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_41 :
    m7a_26abbb_odBoxOk 8
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_42 :
    m7a_26abbb_odBoxOk 8
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_43 :
    m7a_26abbb_odBoxOk 8
      ⟨223, 227, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_44 :
    m7a_26abbb_odBoxOk 8
      ⟨227, 235, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_45 :
    m7a_26abbb_odBoxOk 8
      ⟨235, 243, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_46 :
    m7a_26abbb_odBoxOk 8
      ⟨243, 251, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_47 :
    m7a_26abbb_odBoxOk 8
      ⟨251, 259, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_48 :
    m7a_26abbb_odBoxOk 8
      ⟨259, 267, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_49 :
    m7a_26abbb_odBoxOk 8
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_50 :
    m7a_26abbb_odBoxOk 8
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_51 :
    m7a_26abbb_odBoxOk 8
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_52 :
    m7a_26abbb_odBoxOk 8
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_53 :
    m7a_26abbb_odBoxOk 8
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_54 :
    m7a_26abbb_odBoxOk 8
      ⟨307, 323, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_55 :
    m7a_26abbb_odBoxOk 8
      ⟨323, 339, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_56 :
    m7a_26abbb_odBoxOk 8
      ⟨339, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_57 :
    m7a_26abbb_odBoxOk 8
      ⟨355, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_58 :
    m7a_26abbb_odBoxOk 8
      ⟨371, 387, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_59 :
    m7a_26abbb_odBoxOk 8
      ⟨387, 403, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_60 :
    m7a_26abbb_odBoxOk 8
      ⟨403, 419, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_61 :
    m7a_26abbb_odBoxOk 8
      ⟨419, 435, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_62 :
    m7a_26abbb_odBoxOk 8
      ⟨435, 451, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_63 :
    m7a_26abbb_odBoxOk 8
      ⟨451, 467, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_64 :
    m7a_26abbb_odBoxOk 8
      ⟨467, 499, 16, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_65 :
    m7a_26abbb_odBoxOk 8
      ⟨499, 531, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_66 :
    m7a_26abbb_odBoxOk 8
      ⟨531, 563, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_67 :
    m7a_26abbb_odBoxOk 8
      ⟨563, 595, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_68 :
    m7a_26abbb_odBoxOk 8
      ⟨595, 627, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_69 :
    m7a_26abbb_odBoxOk 8
      ⟨627, 659, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_70 :
    m7a_26abbb_odBoxOk 8
      ⟨659, 691, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_71 :
    m7a_26abbb_odBoxOk 8
      ⟨691, 723, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_26abbb_od8_72 :
    m7a_26abbb_odBoxOk 8
      ⟨723, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_26abbb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_26abbb_pPos m7a_26abbb_pNeg m7a_26abbb_pPosCol m7a_26abbb_pNegCol
      4117 4120 9930 9940 8000 8
      48 1 9 1 m7a_26abbb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_26abbb_od8_72 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
