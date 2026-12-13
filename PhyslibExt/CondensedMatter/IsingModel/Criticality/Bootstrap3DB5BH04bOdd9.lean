/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH04bCore

/-!
# Mixed Odd Chunk 9 for `[0.51805,0.5184]x[1.38825,1.389063]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b5bh_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_04b_od9_0 :
    b5bh_04b_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_1 :
    b5bh_04b_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_2 :
    b5bh_04b_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_3 :
    b5bh_04b_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_4 :
    b5bh_04b_odBoxOk 9
      ⟨164, 165, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_5 :
    b5bh_04b_odBoxOk 9
      ⟨165, 166, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_6 :
    b5bh_04b_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_7 :
    b5bh_04b_odBoxOk 9
      ⟨333, 334, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_8 :
    b5bh_04b_odBoxOk 9
      ⟨334, 335, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_9 :
    b5bh_04b_odBoxOk 9
      ⟨335, 336, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_10 :
    b5bh_04b_odBoxOk 9
      ⟨672, 673, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_11 :
    b5bh_04b_odBoxOk 9
      ⟨673, 674, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_12 :
    b5bh_04b_odBoxOk 9
      ⟨674, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_13 :
    b5bh_04b_odBoxOk 9
      ⟨675, 676, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_14 :
    b5bh_04b_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_15 :
    b5bh_04b_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_16 :
    b5bh_04b_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_17 :
    b5bh_04b_odBoxOk 9
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_18 :
    b5bh_04b_odBoxOk 9
      ⟨171, 172, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_19 :
    b5bh_04b_odBoxOk 9
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_20 :
    b5bh_04b_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_21 :
    b5bh_04b_odBoxOk 9
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_22 :
    b5bh_04b_odBoxOk 9
      ⟨175, 177, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_23 :
    b5bh_04b_odBoxOk 9
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_24 :
    b5bh_04b_odBoxOk 9
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_25 :
    b5bh_04b_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_26 :
    b5bh_04b_odBoxOk 9
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_27 :
    b5bh_04b_odBoxOk 9
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_28 :
    b5bh_04b_odBoxOk 9
      ⟨187, 191, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_29 :
    b5bh_04b_odBoxOk 9
      ⟨191, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_30 :
    b5bh_04b_odBoxOk 9
      ⟨195, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_31 :
    b5bh_04b_odBoxOk 9
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_32 :
    b5bh_04b_odBoxOk 9
      ⟨203, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_33 :
    b5bh_04b_odBoxOk 9
      ⟨207, 211, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_34 :
    b5bh_04b_odBoxOk 9
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_35 :
    b5bh_04b_odBoxOk 9
      ⟨215, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_36 :
    b5bh_04b_odBoxOk 9
      ⟨219, 227, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_37 :
    b5bh_04b_odBoxOk 9
      ⟨227, 235, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_38 :
    b5bh_04b_odBoxOk 9
      ⟨235, 243, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_39 :
    b5bh_04b_odBoxOk 9
      ⟨243, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_40 :
    b5bh_04b_odBoxOk 9
      ⟨251, 259, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_41 :
    b5bh_04b_odBoxOk 9
      ⟨259, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_42 :
    b5bh_04b_odBoxOk 9
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_43 :
    b5bh_04b_odBoxOk 9
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_44 :
    b5bh_04b_odBoxOk 9
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_45 :
    b5bh_04b_odBoxOk 9
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_46 :
    b5bh_04b_odBoxOk 9
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_47 :
    b5bh_04b_odBoxOk 9
      ⟨307, 315, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_48 :
    b5bh_04b_odBoxOk 9
      ⟨315, 323, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_49 :
    b5bh_04b_odBoxOk 9
      ⟨323, 339, 16, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_50 :
    b5bh_04b_odBoxOk 9
      ⟨339, 355, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_51 :
    b5bh_04b_odBoxOk 9
      ⟨355, 371, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_52 :
    b5bh_04b_odBoxOk 9
      ⟨371, 387, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_53 :
    b5bh_04b_odBoxOk 9
      ⟨387, 403, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_54 :
    b5bh_04b_odBoxOk 9
      ⟨403, 419, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_55 :
    b5bh_04b_odBoxOk 9
      ⟨419, 435, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_56 :
    b5bh_04b_odBoxOk 9
      ⟨435, 451, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_57 :
    b5bh_04b_odBoxOk 9
      ⟨451, 467, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_58 :
    b5bh_04b_odBoxOk 9
      ⟨467, 483, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_59 :
    b5bh_04b_odBoxOk 9
      ⟨483, 499, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_60 :
    b5bh_04b_odBoxOk 9
      ⟨499, 531, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_61 :
    b5bh_04b_odBoxOk 9
      ⟨531, 563, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_62 :
    b5bh_04b_odBoxOk 9
      ⟨563, 595, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_63 :
    b5bh_04b_odBoxOk 9
      ⟨595, 627, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_64 :
    b5bh_04b_odBoxOk 9
      ⟨627, 659, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_65 :
    b5bh_04b_odBoxOk 9
      ⟨659, 691, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_66 :
    b5bh_04b_odBoxOk 9
      ⟨691, 723, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od9_67 :
    b5bh_04b_odBoxOk 9
      ⟨723, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bh_04b_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 9
      48 1 10 1 b5bh_04b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od9_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
