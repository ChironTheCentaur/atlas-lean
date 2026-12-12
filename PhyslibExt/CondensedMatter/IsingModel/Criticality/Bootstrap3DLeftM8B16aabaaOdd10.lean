/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaCore

/-!
# Mixed Odd Chunk 10 for `[0.5165,0.51675]x[1.28,1.280625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `m8b_16aabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aabaa_od10_0 :
    m8b_16aabaa_odBoxOk 10
      ⟨88, 89, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_1 :
    m8b_16aabaa_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_2 :
    m8b_16aabaa_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_3 :
    m8b_16aabaa_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_4 :
    m8b_16aabaa_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_5 :
    m8b_16aabaa_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_6 :
    m8b_16aabaa_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_7 :
    m8b_16aabaa_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_8 :
    m8b_16aabaa_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_9 :
    m8b_16aabaa_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_10 :
    m8b_16aabaa_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_11 :
    m8b_16aabaa_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_12 :
    m8b_16aabaa_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_13 :
    m8b_16aabaa_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_14 :
    m8b_16aabaa_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_15 :
    m8b_16aabaa_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_16 :
    m8b_16aabaa_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_17 :
    m8b_16aabaa_odBoxOk 10
      ⟨105, 106, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_18 :
    m8b_16aabaa_odBoxOk 10
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_19 :
    m8b_16aabaa_odBoxOk 10
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_20 :
    m8b_16aabaa_odBoxOk 10
      ⟨108, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_21 :
    m8b_16aabaa_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_22 :
    m8b_16aabaa_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_23 :
    m8b_16aabaa_odBoxOk 10
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_24 :
    m8b_16aabaa_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_25 :
    m8b_16aabaa_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_26 :
    m8b_16aabaa_odBoxOk 10
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_27 :
    m8b_16aabaa_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_28 :
    m8b_16aabaa_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_29 :
    m8b_16aabaa_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_30 :
    m8b_16aabaa_odBoxOk 10
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_31 :
    m8b_16aabaa_odBoxOk 10
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_32 :
    m8b_16aabaa_odBoxOk 10
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_33 :
    m8b_16aabaa_odBoxOk 10
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_34 :
    m8b_16aabaa_odBoxOk 10
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_35 :
    m8b_16aabaa_odBoxOk 10
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_36 :
    m8b_16aabaa_odBoxOk 10
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_37 :
    m8b_16aabaa_odBoxOk 10
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_38 :
    m8b_16aabaa_odBoxOk 10
      ⟨143, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_39 :
    m8b_16aabaa_odBoxOk 10
      ⟨145, 147, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_40 :
    m8b_16aabaa_odBoxOk 10
      ⟨147, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_41 :
    m8b_16aabaa_odBoxOk 10
      ⟨149, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_42 :
    m8b_16aabaa_odBoxOk 10
      ⟨151, 155, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_43 :
    m8b_16aabaa_odBoxOk 10
      ⟨155, 159, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_44 :
    m8b_16aabaa_odBoxOk 10
      ⟨159, 163, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_45 :
    m8b_16aabaa_odBoxOk 10
      ⟨163, 167, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_46 :
    m8b_16aabaa_odBoxOk 10
      ⟨167, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_47 :
    m8b_16aabaa_odBoxOk 10
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_48 :
    m8b_16aabaa_odBoxOk 10
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_49 :
    m8b_16aabaa_odBoxOk 10
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_50 :
    m8b_16aabaa_odBoxOk 10
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_51 :
    m8b_16aabaa_odBoxOk 10
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_52 :
    m8b_16aabaa_odBoxOk 10
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_53 :
    m8b_16aabaa_odBoxOk 10
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_54 :
    m8b_16aabaa_odBoxOk 10
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_55 :
    m8b_16aabaa_odBoxOk 10
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_56 :
    m8b_16aabaa_odBoxOk 10
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_57 :
    m8b_16aabaa_odBoxOk 10
      ⟨211, 215, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_58 :
    m8b_16aabaa_odBoxOk 10
      ⟨215, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_59 :
    m8b_16aabaa_odBoxOk 10
      ⟨219, 227, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_60 :
    m8b_16aabaa_odBoxOk 10
      ⟨227, 235, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_61 :
    m8b_16aabaa_odBoxOk 10
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_62 :
    m8b_16aabaa_odBoxOk 10
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_63 :
    m8b_16aabaa_odBoxOk 10
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_64 :
    m8b_16aabaa_odBoxOk 10
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_65 :
    m8b_16aabaa_odBoxOk 10
      ⟨267, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_66 :
    m8b_16aabaa_odBoxOk 10
      ⟨275, 283, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_67 :
    m8b_16aabaa_odBoxOk 10
      ⟨283, 291, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_68 :
    m8b_16aabaa_odBoxOk 10
      ⟨291, 299, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_69 :
    m8b_16aabaa_odBoxOk 10
      ⟨299, 307, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_70 :
    m8b_16aabaa_odBoxOk 10
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_71 :
    m8b_16aabaa_odBoxOk 10
      ⟨315, 323, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_72 :
    m8b_16aabaa_odBoxOk 10
      ⟨323, 331, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_73 :
    m8b_16aabaa_odBoxOk 10
      ⟨331, 347, 8, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_74 :
    m8b_16aabaa_odBoxOk 10
      ⟨347, 363, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_75 :
    m8b_16aabaa_odBoxOk 10
      ⟨726, 747, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od10_76 :
    m8b_16aabaa_odBoxOk 10
      ⟨747, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 10
      48 1 11 1 m8b_16aabaa_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od10_76 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od11_0 :
    m8b_16aabaa_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_1 :
    m8b_16aabaa_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_2 :
    m8b_16aabaa_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_3 :
    m8b_16aabaa_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_4 :
    m8b_16aabaa_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_5 :
    m8b_16aabaa_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_6 :
    m8b_16aabaa_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_7 :
    m8b_16aabaa_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_8 :
    m8b_16aabaa_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_9 :
    m8b_16aabaa_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_10 :
    m8b_16aabaa_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_11 :
    m8b_16aabaa_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_12 :
    m8b_16aabaa_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_13 :
    m8b_16aabaa_odBoxOk 11
      ⟨109, 111, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_14 :
    m8b_16aabaa_odBoxOk 11
      ⟨111, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_15 :
    m8b_16aabaa_odBoxOk 11
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_16 :
    m8b_16aabaa_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_17 :
    m8b_16aabaa_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_18 :
    m8b_16aabaa_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_19 :
    m8b_16aabaa_odBoxOk 11
      ⟨121, 123, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_20 :
    m8b_16aabaa_odBoxOk 11
      ⟨123, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_21 :
    m8b_16aabaa_odBoxOk 11
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_22 :
    m8b_16aabaa_odBoxOk 11
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_23 :
    m8b_16aabaa_odBoxOk 11
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_24 :
    m8b_16aabaa_odBoxOk 11
      ⟨133, 137, 8, 32, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_25 :
    m8b_16aabaa_odBoxOk 11
      ⟨137, 141, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_26 :
    m8b_16aabaa_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_27 :
    m8b_16aabaa_odBoxOk 11
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_28 :
    m8b_16aabaa_odBoxOk 11
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_29 :
    m8b_16aabaa_odBoxOk 11
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_30 :
    m8b_16aabaa_odBoxOk 11
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_31 :
    m8b_16aabaa_odBoxOk 11
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_32 :
    m8b_16aabaa_odBoxOk 11
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_33 :
    m8b_16aabaa_odBoxOk 11
      ⟨169, 177, 8, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_34 :
    m8b_16aabaa_odBoxOk 11
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_35 :
    m8b_16aabaa_odBoxOk 11
      ⟨185, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_36 :
    m8b_16aabaa_odBoxOk 11
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_37 :
    m8b_16aabaa_odBoxOk 11
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_38 :
    m8b_16aabaa_odBoxOk 11
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_39 :
    m8b_16aabaa_odBoxOk 11
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_40 :
    m8b_16aabaa_odBoxOk 11
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_41 :
    m8b_16aabaa_odBoxOk 11
      ⟨233, 241, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_42 :
    m8b_16aabaa_odBoxOk 11
      ⟨241, 249, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_43 :
    m8b_16aabaa_odBoxOk 11
      ⟨249, 265, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_44 :
    m8b_16aabaa_odBoxOk 11
      ⟨265, 281, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_45 :
    m8b_16aabaa_odBoxOk 11
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_46 :
    m8b_16aabaa_odBoxOk 11
      ⟨297, 313, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_47 :
    m8b_16aabaa_odBoxOk 11
      ⟨313, 329, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_48 :
    m8b_16aabaa_odBoxOk 11
      ⟨329, 345, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_49 :
    m8b_16aabaa_odBoxOk 11
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od11_50 :
    m8b_16aabaa_odBoxOk 11
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 11
      48 1 12 1 m8b_16aabaa_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od11_50 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
