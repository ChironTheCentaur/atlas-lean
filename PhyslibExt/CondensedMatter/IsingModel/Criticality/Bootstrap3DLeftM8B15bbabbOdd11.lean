/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbabbCore

/-!
# Mixed Odd Chunk 11 for `[0.51525,0.5155]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..14]` for `m8b_15bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbabb_od12_0 :
    m8b_15bbabb_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_1 :
    m8b_15bbabb_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_2 :
    m8b_15bbabb_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_3 :
    m8b_15bbabb_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_4 :
    m8b_15bbabb_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_5 :
    m8b_15bbabb_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_6 :
    m8b_15bbabb_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_7 :
    m8b_15bbabb_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_8 :
    m8b_15bbabb_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_9 :
    m8b_15bbabb_odBoxOk 12
      ⟨113, 114, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_10 :
    m8b_15bbabb_odBoxOk 12
      ⟨114, 115, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_11 :
    m8b_15bbabb_odBoxOk 12
      ⟨115, 117, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_12 :
    m8b_15bbabb_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_13 :
    m8b_15bbabb_odBoxOk 12
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_14 :
    m8b_15bbabb_odBoxOk 12
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_15 :
    m8b_15bbabb_odBoxOk 12
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_16 :
    m8b_15bbabb_odBoxOk 12
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_17 :
    m8b_15bbabb_odBoxOk 12
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_18 :
    m8b_15bbabb_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_19 :
    m8b_15bbabb_odBoxOk 12
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_20 :
    m8b_15bbabb_odBoxOk 12
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_21 :
    m8b_15bbabb_odBoxOk 12
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_22 :
    m8b_15bbabb_odBoxOk 12
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_23 :
    m8b_15bbabb_odBoxOk 12
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_24 :
    m8b_15bbabb_odBoxOk 12
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_25 :
    m8b_15bbabb_odBoxOk 12
      ⟨143, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_26 :
    m8b_15bbabb_odBoxOk 12
      ⟨145, 147, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_27 :
    m8b_15bbabb_odBoxOk 12
      ⟨147, 151, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_28 :
    m8b_15bbabb_odBoxOk 12
      ⟨151, 155, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_29 :
    m8b_15bbabb_odBoxOk 12
      ⟨155, 159, 8, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_30 :
    m8b_15bbabb_odBoxOk 12
      ⟨159, 163, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_31 :
    m8b_15bbabb_odBoxOk 12
      ⟨163, 167, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_32 :
    m8b_15bbabb_odBoxOk 12
      ⟨167, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_33 :
    m8b_15bbabb_odBoxOk 12
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_34 :
    m8b_15bbabb_odBoxOk 12
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_35 :
    m8b_15bbabb_odBoxOk 12
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_36 :
    m8b_15bbabb_odBoxOk 12
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_37 :
    m8b_15bbabb_odBoxOk 12
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_38 :
    m8b_15bbabb_odBoxOk 12
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_39 :
    m8b_15bbabb_odBoxOk 12
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_40 :
    m8b_15bbabb_odBoxOk 12
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_41 :
    m8b_15bbabb_odBoxOk 12
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_42 :
    m8b_15bbabb_odBoxOk 12
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_43 :
    m8b_15bbabb_odBoxOk 12
      ⟨211, 215, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_44 :
    m8b_15bbabb_odBoxOk 12
      ⟨215, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_45 :
    m8b_15bbabb_odBoxOk 12
      ⟨219, 223, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_46 :
    m8b_15bbabb_odBoxOk 12
      ⟨223, 227, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_47 :
    m8b_15bbabb_odBoxOk 12
      ⟨227, 235, 8, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_48 :
    m8b_15bbabb_odBoxOk 12
      ⟨235, 243, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_49 :
    m8b_15bbabb_odBoxOk 12
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_50 :
    m8b_15bbabb_odBoxOk 12
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_51 :
    m8b_15bbabb_odBoxOk 12
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_52 :
    m8b_15bbabb_odBoxOk 12
      ⟨267, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_53 :
    m8b_15bbabb_odBoxOk 12
      ⟨275, 283, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_54 :
    m8b_15bbabb_odBoxOk 12
      ⟨283, 291, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_55 :
    m8b_15bbabb_odBoxOk 12
      ⟨291, 299, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_56 :
    m8b_15bbabb_odBoxOk 12
      ⟨299, 307, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_57 :
    m8b_15bbabb_odBoxOk 12
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_58 :
    m8b_15bbabb_odBoxOk 12
      ⟨315, 323, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_59 :
    m8b_15bbabb_odBoxOk 12
      ⟨323, 331, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_60 :
    m8b_15bbabb_odBoxOk 12
      ⟨331, 339, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_61 :
    m8b_15bbabb_odBoxOk 12
      ⟨339, 355, 8, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_62 :
    m8b_15bbabb_odBoxOk 12
      ⟨710, 739, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od12_63 :
    m8b_15bbabb_odBoxOk 12
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbabb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbabb_pPos m8b_15bbabb_pNeg m8b_15bbabb_pPosCol m8b_15bbabb_pNegCol
      4122 4124 10875 10880 8000 12
      48 1 13 1 m8b_15bbabb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od12_63 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbabb_od13_0 :
    m8b_15bbabb_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_1 :
    m8b_15bbabb_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_2 :
    m8b_15bbabb_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_3 :
    m8b_15bbabb_odBoxOk 13
      ⟨117, 119, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_4 :
    m8b_15bbabb_odBoxOk 13
      ⟨119, 121, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_5 :
    m8b_15bbabb_odBoxOk 13
      ⟨121, 123, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_6 :
    m8b_15bbabb_odBoxOk 13
      ⟨123, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_7 :
    m8b_15bbabb_odBoxOk 13
      ⟨125, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_8 :
    m8b_15bbabb_odBoxOk 13
      ⟨127, 129, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_9 :
    m8b_15bbabb_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_10 :
    m8b_15bbabb_odBoxOk 13
      ⟨131, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_11 :
    m8b_15bbabb_odBoxOk 13
      ⟨133, 135, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_12 :
    m8b_15bbabb_odBoxOk 13
      ⟨135, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_13 :
    m8b_15bbabb_odBoxOk 13
      ⟨137, 139, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_14 :
    m8b_15bbabb_odBoxOk 13
      ⟨139, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_15 :
    m8b_15bbabb_odBoxOk 13
      ⟨141, 145, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_16 :
    m8b_15bbabb_odBoxOk 13
      ⟨145, 149, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_17 :
    m8b_15bbabb_odBoxOk 13
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_18 :
    m8b_15bbabb_odBoxOk 13
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_19 :
    m8b_15bbabb_odBoxOk 13
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_20 :
    m8b_15bbabb_odBoxOk 13
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_21 :
    m8b_15bbabb_odBoxOk 13
      ⟨165, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_22 :
    m8b_15bbabb_odBoxOk 13
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_23 :
    m8b_15bbabb_odBoxOk 13
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_24 :
    m8b_15bbabb_odBoxOk 13
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_25 :
    m8b_15bbabb_odBoxOk 13
      ⟨181, 189, 8, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_26 :
    m8b_15bbabb_odBoxOk 13
      ⟨189, 197, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_27 :
    m8b_15bbabb_odBoxOk 13
      ⟨197, 205, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_28 :
    m8b_15bbabb_odBoxOk 13
      ⟨205, 213, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_29 :
    m8b_15bbabb_odBoxOk 13
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_30 :
    m8b_15bbabb_odBoxOk 13
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_31 :
    m8b_15bbabb_odBoxOk 13
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_32 :
    m8b_15bbabb_odBoxOk 13
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_33 :
    m8b_15bbabb_odBoxOk 13
      ⟨245, 253, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_34 :
    m8b_15bbabb_odBoxOk 13
      ⟨253, 269, 8, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_35 :
    m8b_15bbabb_odBoxOk 13
      ⟨269, 285, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_36 :
    m8b_15bbabb_odBoxOk 13
      ⟨285, 301, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_37 :
    m8b_15bbabb_odBoxOk 13
      ⟨301, 317, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_38 :
    m8b_15bbabb_odBoxOk 13
      ⟨317, 333, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_39 :
    m8b_15bbabb_odBoxOk 13
      ⟨333, 349, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_40 :
    m8b_15bbabb_odBoxOk 13
      ⟨349, 365, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od13_41 :
    m8b_15bbabb_odBoxOk 13
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbabb_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbabb_pPos m8b_15bbabb_pNeg m8b_15bbabb_pPosCol m8b_15bbabb_pNegCol
      4122 4124 10875 10880 8000 13
      48 1 14 1 m8b_15bbabb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od13_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbabb_od14_0 :
    m8b_15bbabb_odBoxOk 14
      ⟨120, 121, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_1 :
    m8b_15bbabb_odBoxOk 14
      ⟨121, 122, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_2 :
    m8b_15bbabb_odBoxOk 14
      ⟨122, 123, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_3 :
    m8b_15bbabb_odBoxOk 14
      ⟨123, 124, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_4 :
    m8b_15bbabb_odBoxOk 14
      ⟨62, 63, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_5 :
    m8b_15bbabb_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_6 :
    m8b_15bbabb_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_7 :
    m8b_15bbabb_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_8 :
    m8b_15bbabb_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_9 :
    m8b_15bbabb_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_10 :
    m8b_15bbabb_odBoxOk 14
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_11 :
    m8b_15bbabb_odBoxOk 14
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_12 :
    m8b_15bbabb_odBoxOk 14
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_13 :
    m8b_15bbabb_odBoxOk 14
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_14 :
    m8b_15bbabb_odBoxOk 14
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_15 :
    m8b_15bbabb_odBoxOk 14
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_16 :
    m8b_15bbabb_odBoxOk 14
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_17 :
    m8b_15bbabb_odBoxOk 14
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_18 :
    m8b_15bbabb_odBoxOk 14
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_19 :
    m8b_15bbabb_odBoxOk 14
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_20 :
    m8b_15bbabb_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_21 :
    m8b_15bbabb_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_22 :
    m8b_15bbabb_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_23 :
    m8b_15bbabb_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_24 :
    m8b_15bbabb_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_25 :
    m8b_15bbabb_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_26 :
    m8b_15bbabb_odBoxOk 14
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_27 :
    m8b_15bbabb_odBoxOk 14
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_28 :
    m8b_15bbabb_odBoxOk 14
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_29 :
    m8b_15bbabb_odBoxOk 14
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_30 :
    m8b_15bbabb_odBoxOk 14
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_31 :
    m8b_15bbabb_odBoxOk 14
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_32 :
    m8b_15bbabb_odBoxOk 14
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_33 :
    m8b_15bbabb_odBoxOk 14
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_34 :
    m8b_15bbabb_odBoxOk 14
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_35 :
    m8b_15bbabb_odBoxOk 14
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_36 :
    m8b_15bbabb_odBoxOk 14
      ⟨115, 119, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_37 :
    m8b_15bbabb_odBoxOk 14
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_38 :
    m8b_15bbabb_odBoxOk 14
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_39 :
    m8b_15bbabb_odBoxOk 14
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_40 :
    m8b_15bbabb_odBoxOk 14
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_41 :
    m8b_15bbabb_odBoxOk 14
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_42 :
    m8b_15bbabb_odBoxOk 14
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_43 :
    m8b_15bbabb_odBoxOk 14
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_44 :
    m8b_15bbabb_odBoxOk 14
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_45 :
    m8b_15bbabb_odBoxOk 14
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_46 :
    m8b_15bbabb_odBoxOk 14
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_47 :
    m8b_15bbabb_odBoxOk 14
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_48 :
    m8b_15bbabb_odBoxOk 14
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_49 :
    m8b_15bbabb_odBoxOk 14
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_50 :
    m8b_15bbabb_odBoxOk 14
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_51 :
    m8b_15bbabb_odBoxOk 14
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_52 :
    m8b_15bbabb_odBoxOk 14
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od14_53 :
    m8b_15bbabb_odBoxOk 14
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbabb_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbabb_pPos m8b_15bbabb_pNeg m8b_15bbabb_pPosCol m8b_15bbabb_pNegCol
      4122 4124 10875 10880 8000 14
      48 1 15 1 m8b_15bbabb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od14_53 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
