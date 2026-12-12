/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A06aaCore

/-!
# Mixed Odd Chunk 6 for `[0.517,0.5184]x[1.236,1.2375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b3a_06aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_06aa_od6_0 :
    b3a_06aa_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_1 :
    b3a_06aa_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_2 :
    b3a_06aa_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_3 :
    b3a_06aa_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_4 :
    b3a_06aa_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_5 :
    b3a_06aa_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_6 :
    b3a_06aa_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_7 :
    b3a_06aa_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_8 :
    b3a_06aa_odBoxOk 6
      ⟨235, 237, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_9 :
    b3a_06aa_odBoxOk 6
      ⟨237, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_10 :
    b3a_06aa_odBoxOk 6
      ⟨239, 241, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_11 :
    b3a_06aa_odBoxOk 6
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_12 :
    b3a_06aa_odBoxOk 6
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_13 :
    b3a_06aa_odBoxOk 6
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_14 :
    b3a_06aa_odBoxOk 6
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_15 :
    b3a_06aa_odBoxOk 6
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_16 :
    b3a_06aa_odBoxOk 6
      ⟨251, 255, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_17 :
    b3a_06aa_odBoxOk 6
      ⟨255, 259, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_18 :
    b3a_06aa_odBoxOk 6
      ⟨259, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_19 :
    b3a_06aa_odBoxOk 6
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_20 :
    b3a_06aa_odBoxOk 6
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_21 :
    b3a_06aa_odBoxOk 6
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_22 :
    b3a_06aa_odBoxOk 6
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_23 :
    b3a_06aa_odBoxOk 6
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_24 :
    b3a_06aa_odBoxOk 6
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_25 :
    b3a_06aa_odBoxOk 6
      ⟨287, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_26 :
    b3a_06aa_odBoxOk 6
      ⟨291, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_27 :
    b3a_06aa_odBoxOk 6
      ⟨299, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_28 :
    b3a_06aa_odBoxOk 6
      ⟨307, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_29 :
    b3a_06aa_odBoxOk 6
      ⟨315, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_30 :
    b3a_06aa_odBoxOk 6
      ⟨323, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_31 :
    b3a_06aa_odBoxOk 6
      ⟨331, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_32 :
    b3a_06aa_odBoxOk 6
      ⟨339, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_33 :
    b3a_06aa_odBoxOk 6
      ⟨347, 355, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_34 :
    b3a_06aa_odBoxOk 6
      ⟨355, 363, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_35 :
    b3a_06aa_odBoxOk 6
      ⟨363, 371, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_36 :
    b3a_06aa_odBoxOk 6
      ⟨371, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_37 :
    b3a_06aa_odBoxOk 6
      ⟨387, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_38 :
    b3a_06aa_odBoxOk 6
      ⟨403, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_39 :
    b3a_06aa_odBoxOk 6
      ⟨419, 435, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_40 :
    b3a_06aa_odBoxOk 6
      ⟨435, 451, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_41 :
    b3a_06aa_odBoxOk 6
      ⟨451, 467, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_42 :
    b3a_06aa_odBoxOk 6
      ⟨467, 483, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_43 :
    b3a_06aa_odBoxOk 6
      ⟨483, 499, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_44 :
    b3a_06aa_odBoxOk 6
      ⟨499, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_45 :
    b3a_06aa_odBoxOk 6
      ⟨515, 547, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_46 :
    b3a_06aa_odBoxOk 6
      ⟨547, 579, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_47 :
    b3a_06aa_odBoxOk 6
      ⟨579, 611, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_48 :
    b3a_06aa_odBoxOk 6
      ⟨611, 643, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_49 :
    b3a_06aa_odBoxOk 6
      ⟨643, 675, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_50 :
    b3a_06aa_odBoxOk 6
      ⟨675, 707, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_51 :
    b3a_06aa_odBoxOk 6
      ⟨707, 739, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_52 :
    b3a_06aa_odBoxOk 6
      ⟨739, 771, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_53 :
    b3a_06aa_odBoxOk 6
      ⟨771, 803, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_54 :
    b3a_06aa_odBoxOk 6
      ⟨803, 867, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_55 :
    b3a_06aa_odBoxOk 6
      ⟨867, 931, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_56 :
    b3a_06aa_odBoxOk 6
      ⟨931, 995, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_57 :
    b3a_06aa_odBoxOk 6
      ⟨995, 1059, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_58 :
    b3a_06aa_odBoxOk 6
      ⟨1059, 1123, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_59 :
    b3a_06aa_odBoxOk 6
      ⟨1123, 1187, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_60 :
    b3a_06aa_odBoxOk 6
      ⟨1187, 1251, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_61 :
    b3a_06aa_odBoxOk 6
      ⟨1251, 1315, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_62 :
    b3a_06aa_odBoxOk 6
      ⟨1315, 1379, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_63 :
    b3a_06aa_odBoxOk 6
      ⟨1379, 1507, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06aa_od6_64 :
    b3a_06aa_odBoxOk 6
      ⟨1507, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3a_06aa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_06aa_pPos b3a_06aa_pNeg b3a_06aa_pPosCol b3a_06aa_pNegCol
      5170 5184 12360 12375 10000 6
      48 1 7 1 b3a_06aa_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06aa_od6_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
