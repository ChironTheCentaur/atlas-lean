/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06abbCore

/-!
# Mixed Odd Chunk 9 for `[0.51425,0.515]x[1.335938,1.336875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m7bblo_06abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06abb_od9_0 :
    m7bblo_06abb_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_1 :
    m7bblo_06abb_odBoxOk 9
      ⟨161, 162, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_2 :
    m7bblo_06abb_odBoxOk 9
      ⟨324, 325, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_3 :
    m7bblo_06abb_odBoxOk 9
      ⟨325, 326, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_4 :
    m7bblo_06abb_odBoxOk 9
      ⟨326, 327, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_5 :
    m7bblo_06abb_odBoxOk 9
      ⟨327, 328, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_6 :
    m7bblo_06abb_odBoxOk 9
      ⟨328, 329, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_7 :
    m7bblo_06abb_odBoxOk 9
      ⟨329, 330, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_8 :
    m7bblo_06abb_odBoxOk 9
      ⟨330, 331, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_9 :
    m7bblo_06abb_odBoxOk 9
      ⟨331, 332, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_10 :
    m7bblo_06abb_odBoxOk 9
      ⟨332, 333, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_11 :
    m7bblo_06abb_odBoxOk 9
      ⟨333, 334, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_12 :
    m7bblo_06abb_odBoxOk 9
      ⟨334, 335, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_13 :
    m7bblo_06abb_odBoxOk 9
      ⟨335, 336, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_14 :
    m7bblo_06abb_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_15 :
    m7bblo_06abb_odBoxOk 9
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_16 :
    m7bblo_06abb_odBoxOk 9
      ⟨169, 170, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_17 :
    m7bblo_06abb_odBoxOk 9
      ⟨170, 171, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_18 :
    m7bblo_06abb_odBoxOk 9
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_19 :
    m7bblo_06abb_odBoxOk 9
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_20 :
    m7bblo_06abb_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_21 :
    m7bblo_06abb_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_22 :
    m7bblo_06abb_odBoxOk 9
      ⟨175, 177, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_23 :
    m7bblo_06abb_odBoxOk 9
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_24 :
    m7bblo_06abb_odBoxOk 9
      ⟨179, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_25 :
    m7bblo_06abb_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_26 :
    m7bblo_06abb_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_27 :
    m7bblo_06abb_odBoxOk 9
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_28 :
    m7bblo_06abb_odBoxOk 9
      ⟨187, 191, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_29 :
    m7bblo_06abb_odBoxOk 9
      ⟨191, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_30 :
    m7bblo_06abb_odBoxOk 9
      ⟨195, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_31 :
    m7bblo_06abb_odBoxOk 9
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_32 :
    m7bblo_06abb_odBoxOk 9
      ⟨203, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_33 :
    m7bblo_06abb_odBoxOk 9
      ⟨207, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_34 :
    m7bblo_06abb_odBoxOk 9
      ⟨211, 219, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_35 :
    m7bblo_06abb_odBoxOk 9
      ⟨219, 227, 16, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_36 :
    m7bblo_06abb_odBoxOk 9
      ⟨227, 235, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_37 :
    m7bblo_06abb_odBoxOk 9
      ⟨235, 243, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_38 :
    m7bblo_06abb_odBoxOk 9
      ⟨243, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_39 :
    m7bblo_06abb_odBoxOk 9
      ⟨251, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_40 :
    m7bblo_06abb_odBoxOk 9
      ⟨259, 275, 16, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_41 :
    m7bblo_06abb_odBoxOk 9
      ⟨275, 291, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_42 :
    m7bblo_06abb_odBoxOk 9
      ⟨291, 307, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_43 :
    m7bblo_06abb_odBoxOk 9
      ⟨307, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_44 :
    m7bblo_06abb_odBoxOk 9
      ⟨323, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_45 :
    m7bblo_06abb_odBoxOk 9
      ⟨339, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_46 :
    m7bblo_06abb_odBoxOk 9
      ⟨355, 371, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_47 :
    m7bblo_06abb_odBoxOk 9
      ⟨371, 403, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_48 :
    m7bblo_06abb_odBoxOk 9
      ⟨403, 435, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_49 :
    m7bblo_06abb_odBoxOk 9
      ⟨435, 467, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_50 :
    m7bblo_06abb_odBoxOk 9
      ⟨467, 499, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_51 :
    m7bblo_06abb_odBoxOk 9
      ⟨499, 531, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_52 :
    m7bblo_06abb_odBoxOk 9
      ⟨531, 563, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_53 :
    m7bblo_06abb_odBoxOk 9
      ⟨563, 595, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_54 :
    m7bblo_06abb_odBoxOk 9
      ⟨595, 659, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_55 :
    m7bblo_06abb_odBoxOk 9
      ⟨659, 723, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od9_56 :
    m7bblo_06abb_odBoxOk 9
      ⟨723, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_06abb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 9
      48 1 10 1 m7bblo_06abb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od9_56 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
