/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09abaCore

/-!
# Mixed Odd Chunk 9 for `[0.51425,0.515]x[1.29,1.29125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m7ba_09aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_09aba_od9_0 :
    m7ba_09aba_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_1 :
    m7ba_09aba_odBoxOk 9
      ⟨161, 162, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_2 :
    m7ba_09aba_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_3 :
    m7ba_09aba_odBoxOk 9
      ⟨163, 164, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_4 :
    m7ba_09aba_odBoxOk 9
      ⟨164, 165, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_5 :
    m7ba_09aba_odBoxOk 9
      ⟨165, 166, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_6 :
    m7ba_09aba_odBoxOk 9
      ⟨166, 167, 16, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_7 :
    m7ba_09aba_odBoxOk 9
      ⟨167, 168, 16, 38, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_8 :
    m7ba_09aba_odBoxOk 9
      ⟨336, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_9 :
    m7ba_09aba_odBoxOk 9
      ⟨337, 338, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_10 :
    m7ba_09aba_odBoxOk 9
      ⟨169, 170, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_11 :
    m7ba_09aba_odBoxOk 9
      ⟨170, 171, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_12 :
    m7ba_09aba_odBoxOk 9
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_13 :
    m7ba_09aba_odBoxOk 9
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_14 :
    m7ba_09aba_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_15 :
    m7ba_09aba_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_16 :
    m7ba_09aba_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_17 :
    m7ba_09aba_odBoxOk 9
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_18 :
    m7ba_09aba_odBoxOk 9
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_19 :
    m7ba_09aba_odBoxOk 9
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_20 :
    m7ba_09aba_odBoxOk 9
      ⟨179, 181, 16, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_21 :
    m7ba_09aba_odBoxOk 9
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_22 :
    m7ba_09aba_odBoxOk 9
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_23 :
    m7ba_09aba_odBoxOk 9
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_24 :
    m7ba_09aba_odBoxOk 9
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_25 :
    m7ba_09aba_odBoxOk 9
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_26 :
    m7ba_09aba_odBoxOk 9
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_27 :
    m7ba_09aba_odBoxOk 9
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_28 :
    m7ba_09aba_odBoxOk 9
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_29 :
    m7ba_09aba_odBoxOk 9
      ⟨197, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_30 :
    m7ba_09aba_odBoxOk 9
      ⟨199, 203, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_31 :
    m7ba_09aba_odBoxOk 9
      ⟨203, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_32 :
    m7ba_09aba_odBoxOk 9
      ⟨207, 211, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_33 :
    m7ba_09aba_odBoxOk 9
      ⟨211, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_34 :
    m7ba_09aba_odBoxOk 9
      ⟨215, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_35 :
    m7ba_09aba_odBoxOk 9
      ⟨219, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_36 :
    m7ba_09aba_odBoxOk 9
      ⟨223, 227, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_37 :
    m7ba_09aba_odBoxOk 9
      ⟨227, 231, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_38 :
    m7ba_09aba_odBoxOk 9
      ⟨231, 235, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_39 :
    m7ba_09aba_odBoxOk 9
      ⟨235, 239, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_40 :
    m7ba_09aba_odBoxOk 9
      ⟨239, 243, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_41 :
    m7ba_09aba_odBoxOk 9
      ⟨243, 251, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_42 :
    m7ba_09aba_odBoxOk 9
      ⟨251, 259, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_43 :
    m7ba_09aba_odBoxOk 9
      ⟨259, 267, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_44 :
    m7ba_09aba_odBoxOk 9
      ⟨267, 275, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_45 :
    m7ba_09aba_odBoxOk 9
      ⟨275, 283, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_46 :
    m7ba_09aba_odBoxOk 9
      ⟨283, 291, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_47 :
    m7ba_09aba_odBoxOk 9
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_48 :
    m7ba_09aba_odBoxOk 9
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_49 :
    m7ba_09aba_odBoxOk 9
      ⟨307, 315, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_50 :
    m7ba_09aba_odBoxOk 9
      ⟨315, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_51 :
    m7ba_09aba_odBoxOk 9
      ⟨323, 331, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_52 :
    m7ba_09aba_odBoxOk 9
      ⟨331, 339, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_53 :
    m7ba_09aba_odBoxOk 9
      ⟨339, 355, 16, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_54 :
    m7ba_09aba_odBoxOk 9
      ⟨355, 371, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_55 :
    m7ba_09aba_odBoxOk 9
      ⟨371, 387, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_56 :
    m7ba_09aba_odBoxOk 9
      ⟨387, 403, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_57 :
    m7ba_09aba_odBoxOk 9
      ⟨403, 419, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_58 :
    m7ba_09aba_odBoxOk 9
      ⟨419, 435, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_59 :
    m7ba_09aba_odBoxOk 9
      ⟨435, 451, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_60 :
    m7ba_09aba_odBoxOk 9
      ⟨451, 467, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_61 :
    m7ba_09aba_odBoxOk 9
      ⟨467, 483, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_62 :
    m7ba_09aba_odBoxOk 9
      ⟨483, 499, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_63 :
    m7ba_09aba_odBoxOk 9
      ⟨499, 515, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_64 :
    m7ba_09aba_odBoxOk 9
      ⟨515, 531, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_65 :
    m7ba_09aba_odBoxOk 9
      ⟨531, 563, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_66 :
    m7ba_09aba_odBoxOk 9
      ⟨563, 595, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_67 :
    m7ba_09aba_odBoxOk 9
      ⟨595, 627, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_68 :
    m7ba_09aba_odBoxOk 9
      ⟨627, 659, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_69 :
    m7ba_09aba_odBoxOk 9
      ⟨659, 691, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_70 :
    m7ba_09aba_odBoxOk 9
      ⟨691, 723, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od9_71 :
    m7ba_09aba_odBoxOk 9
      ⟨723, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_09aba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 9
      48 1 10 1 m7ba_09aba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od9_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
