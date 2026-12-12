/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A07abCore

/-!
# Mixed Odd Chunk 6 for `[0.517,0.5184]x[1.2435,1.245]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b3a_07ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_07ab_od6_0 :
    b3a_07ab_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_1 :
    b3a_07ab_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_2 :
    b3a_07ab_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_3 :
    b3a_07ab_odBoxOk 6
      ⟨115, 116, 16, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_4 :
    b3a_07ab_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_5 :
    b3a_07ab_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_6 :
    b3a_07ab_odBoxOk 6
      ⟨117, 118, 16, 41, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_7 :
    b3a_07ab_odBoxOk 6
      ⟨118, 119, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_8 :
    b3a_07ab_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_9 :
    b3a_07ab_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_10 :
    b3a_07ab_odBoxOk 6
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_11 :
    b3a_07ab_odBoxOk 6
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_12 :
    b3a_07ab_odBoxOk 6
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_13 :
    b3a_07ab_odBoxOk 6
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_14 :
    b3a_07ab_odBoxOk 6
      ⟨125, 127, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_15 :
    b3a_07ab_odBoxOk 6
      ⟨127, 129, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_16 :
    b3a_07ab_odBoxOk 6
      ⟨129, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_17 :
    b3a_07ab_odBoxOk 6
      ⟨131, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_18 :
    b3a_07ab_odBoxOk 6
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_19 :
    b3a_07ab_odBoxOk 6
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_20 :
    b3a_07ab_odBoxOk 6
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_21 :
    b3a_07ab_odBoxOk 6
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_22 :
    b3a_07ab_odBoxOk 6
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_23 :
    b3a_07ab_odBoxOk 6
      ⟨143, 145, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_24 :
    b3a_07ab_odBoxOk 6
      ⟨145, 147, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_25 :
    b3a_07ab_odBoxOk 6
      ⟨147, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_26 :
    b3a_07ab_odBoxOk 6
      ⟨151, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_27 :
    b3a_07ab_odBoxOk 6
      ⟨155, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_28 :
    b3a_07ab_odBoxOk 6
      ⟨159, 163, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_29 :
    b3a_07ab_odBoxOk 6
      ⟨163, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_30 :
    b3a_07ab_odBoxOk 6
      ⟨167, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_31 :
    b3a_07ab_odBoxOk 6
      ⟨171, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_32 :
    b3a_07ab_odBoxOk 6
      ⟨175, 179, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_33 :
    b3a_07ab_odBoxOk 6
      ⟨179, 183, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_34 :
    b3a_07ab_odBoxOk 6
      ⟨183, 187, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_35 :
    b3a_07ab_odBoxOk 6
      ⟨187, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_36 :
    b3a_07ab_odBoxOk 6
      ⟨195, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_37 :
    b3a_07ab_odBoxOk 6
      ⟨203, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_38 :
    b3a_07ab_odBoxOk 6
      ⟨211, 219, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_39 :
    b3a_07ab_odBoxOk 6
      ⟨219, 227, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_40 :
    b3a_07ab_odBoxOk 6
      ⟨227, 235, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_41 :
    b3a_07ab_odBoxOk 6
      ⟨235, 243, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_42 :
    b3a_07ab_odBoxOk 6
      ⟨243, 251, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_43 :
    b3a_07ab_odBoxOk 6
      ⟨251, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_44 :
    b3a_07ab_odBoxOk 6
      ⟨259, 275, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_45 :
    b3a_07ab_odBoxOk 6
      ⟨275, 291, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_46 :
    b3a_07ab_odBoxOk 6
      ⟨291, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_47 :
    b3a_07ab_odBoxOk 6
      ⟨307, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_48 :
    b3a_07ab_odBoxOk 6
      ⟨323, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_49 :
    b3a_07ab_odBoxOk 6
      ⟨339, 355, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_50 :
    b3a_07ab_odBoxOk 6
      ⟨355, 371, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_51 :
    b3a_07ab_odBoxOk 6
      ⟨371, 387, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_52 :
    b3a_07ab_odBoxOk 6
      ⟨387, 403, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_53 :
    b3a_07ab_odBoxOk 6
      ⟨403, 435, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_54 :
    b3a_07ab_odBoxOk 6
      ⟨435, 467, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_55 :
    b3a_07ab_odBoxOk 6
      ⟨467, 499, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_56 :
    b3a_07ab_odBoxOk 6
      ⟨499, 531, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_57 :
    b3a_07ab_odBoxOk 6
      ⟨531, 563, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_58 :
    b3a_07ab_odBoxOk 6
      ⟨563, 595, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_59 :
    b3a_07ab_odBoxOk 6
      ⟨595, 627, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_60 :
    b3a_07ab_odBoxOk 6
      ⟨627, 659, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_61 :
    b3a_07ab_odBoxOk 6
      ⟨659, 691, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_62 :
    b3a_07ab_odBoxOk 6
      ⟨691, 755, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od6_63 :
    b3a_07ab_odBoxOk 6
      ⟨755, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3a_07ab_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_07ab_pPos b3a_07ab_pNeg b3a_07ab_pPosCol b3a_07ab_pNegCol
      5170 5184 12435 12450 10000 6
      48 1 7 1 b3a_07ab_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od6_63 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
