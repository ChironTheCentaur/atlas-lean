/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR04baaCore

/-!
# Mixed Odd Chunk 10 for `[0.514625,0.514813]x[1.374375,1.375078]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `m7hbbr_04baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_04baa_od10_0 :
    m7hbbr_04baa_odBoxOk 10
      ⟨88, 89, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_1 :
    m7hbbr_04baa_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_2 :
    m7hbbr_04baa_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_3 :
    m7hbbr_04baa_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_4 :
    m7hbbr_04baa_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_5 :
    m7hbbr_04baa_odBoxOk 10
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_6 :
    m7hbbr_04baa_odBoxOk 10
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_7 :
    m7hbbr_04baa_odBoxOk 10
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_8 :
    m7hbbr_04baa_odBoxOk 10
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_9 :
    m7hbbr_04baa_odBoxOk 10
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_10 :
    m7hbbr_04baa_odBoxOk 10
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_11 :
    m7hbbr_04baa_odBoxOk 10
      ⟨99, 100, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_12 :
    m7hbbr_04baa_odBoxOk 10
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_13 :
    m7hbbr_04baa_odBoxOk 10
      ⟨101, 103, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_14 :
    m7hbbr_04baa_odBoxOk 10
      ⟨103, 105, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_15 :
    m7hbbr_04baa_odBoxOk 10
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_16 :
    m7hbbr_04baa_odBoxOk 10
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_17 :
    m7hbbr_04baa_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_18 :
    m7hbbr_04baa_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_19 :
    m7hbbr_04baa_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_20 :
    m7hbbr_04baa_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_21 :
    m7hbbr_04baa_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_22 :
    m7hbbr_04baa_odBoxOk 10
      ⟨119, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_23 :
    m7hbbr_04baa_odBoxOk 10
      ⟨121, 123, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_24 :
    m7hbbr_04baa_odBoxOk 10
      ⟨123, 125, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_25 :
    m7hbbr_04baa_odBoxOk 10
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_26 :
    m7hbbr_04baa_odBoxOk 10
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_27 :
    m7hbbr_04baa_odBoxOk 10
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_28 :
    m7hbbr_04baa_odBoxOk 10
      ⟨131, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_29 :
    m7hbbr_04baa_odBoxOk 10
      ⟨133, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_30 :
    m7hbbr_04baa_odBoxOk 10
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_31 :
    m7hbbr_04baa_odBoxOk 10
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_32 :
    m7hbbr_04baa_odBoxOk 10
      ⟨139, 143, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_33 :
    m7hbbr_04baa_odBoxOk 10
      ⟨143, 147, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_34 :
    m7hbbr_04baa_odBoxOk 10
      ⟨147, 151, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_35 :
    m7hbbr_04baa_odBoxOk 10
      ⟨151, 155, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_36 :
    m7hbbr_04baa_odBoxOk 10
      ⟨155, 159, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_37 :
    m7hbbr_04baa_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_38 :
    m7hbbr_04baa_odBoxOk 10
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_39 :
    m7hbbr_04baa_odBoxOk 10
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_40 :
    m7hbbr_04baa_odBoxOk 10
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_41 :
    m7hbbr_04baa_odBoxOk 10
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_42 :
    m7hbbr_04baa_odBoxOk 10
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_43 :
    m7hbbr_04baa_odBoxOk 10
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_44 :
    m7hbbr_04baa_odBoxOk 10
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_45 :
    m7hbbr_04baa_odBoxOk 10
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_46 :
    m7hbbr_04baa_odBoxOk 10
      ⟨195, 199, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_47 :
    m7hbbr_04baa_odBoxOk 10
      ⟨199, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_48 :
    m7hbbr_04baa_odBoxOk 10
      ⟨203, 211, 8, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_49 :
    m7hbbr_04baa_odBoxOk 10
      ⟨211, 219, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_50 :
    m7hbbr_04baa_odBoxOk 10
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_51 :
    m7hbbr_04baa_odBoxOk 10
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_52 :
    m7hbbr_04baa_odBoxOk 10
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_53 :
    m7hbbr_04baa_odBoxOk 10
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_54 :
    m7hbbr_04baa_odBoxOk 10
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_55 :
    m7hbbr_04baa_odBoxOk 10
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_56 :
    m7hbbr_04baa_odBoxOk 10
      ⟨267, 275, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_57 :
    m7hbbr_04baa_odBoxOk 10
      ⟨275, 283, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_58 :
    m7hbbr_04baa_odBoxOk 10
      ⟨283, 291, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_59 :
    m7hbbr_04baa_odBoxOk 10
      ⟨291, 299, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_60 :
    m7hbbr_04baa_odBoxOk 10
      ⟨299, 307, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_61 :
    m7hbbr_04baa_odBoxOk 10
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_62 :
    m7hbbr_04baa_odBoxOk 10
      ⟨315, 331, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_63 :
    m7hbbr_04baa_odBoxOk 10
      ⟨331, 347, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_64 :
    m7hbbr_04baa_odBoxOk 10
      ⟨347, 363, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_65 :
    m7hbbr_04baa_odBoxOk 10
      ⟨726, 747, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od10_66 :
    m7hbbr_04baa_odBoxOk 10
      ⟨747, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_04baa_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04baa_pPos m7hbbr_04baa_pNeg m7hbbr_04baa_pPosCol m7hbbr_04baa_pNegCol
      32936 32948 87960 88005 64000 10
      48 1 11 1 m7hbbr_04baa_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od10_66 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_04baa_od11_0 :
    m7hbbr_04baa_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_1 :
    m7hbbr_04baa_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_2 :
    m7hbbr_04baa_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_3 :
    m7hbbr_04baa_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_4 :
    m7hbbr_04baa_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_5 :
    m7hbbr_04baa_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_6 :
    m7hbbr_04baa_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_7 :
    m7hbbr_04baa_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_8 :
    m7hbbr_04baa_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_9 :
    m7hbbr_04baa_odBoxOk 11
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_10 :
    m7hbbr_04baa_odBoxOk 11
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_11 :
    m7hbbr_04baa_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_12 :
    m7hbbr_04baa_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_13 :
    m7hbbr_04baa_odBoxOk 11
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_14 :
    m7hbbr_04baa_odBoxOk 11
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_15 :
    m7hbbr_04baa_odBoxOk 11
      ⟨111, 113, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_16 :
    m7hbbr_04baa_odBoxOk 11
      ⟨113, 115, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_17 :
    m7hbbr_04baa_odBoxOk 11
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_18 :
    m7hbbr_04baa_odBoxOk 11
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_19 :
    m7hbbr_04baa_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_20 :
    m7hbbr_04baa_odBoxOk 11
      ⟨121, 123, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_21 :
    m7hbbr_04baa_odBoxOk 11
      ⟨123, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_22 :
    m7hbbr_04baa_odBoxOk 11
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_23 :
    m7hbbr_04baa_odBoxOk 11
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_24 :
    m7hbbr_04baa_odBoxOk 11
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_25 :
    m7hbbr_04baa_odBoxOk 11
      ⟨133, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_26 :
    m7hbbr_04baa_odBoxOk 11
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_27 :
    m7hbbr_04baa_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_28 :
    m7hbbr_04baa_odBoxOk 11
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_29 :
    m7hbbr_04baa_odBoxOk 11
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_30 :
    m7hbbr_04baa_odBoxOk 11
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_31 :
    m7hbbr_04baa_odBoxOk 11
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_32 :
    m7hbbr_04baa_odBoxOk 11
      ⟨161, 169, 8, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_33 :
    m7hbbr_04baa_odBoxOk 11
      ⟨169, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_34 :
    m7hbbr_04baa_odBoxOk 11
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_35 :
    m7hbbr_04baa_odBoxOk 11
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_36 :
    m7hbbr_04baa_odBoxOk 11
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_37 :
    m7hbbr_04baa_odBoxOk 11
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_38 :
    m7hbbr_04baa_odBoxOk 11
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_39 :
    m7hbbr_04baa_odBoxOk 11
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_40 :
    m7hbbr_04baa_odBoxOk 11
      ⟨225, 233, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_41 :
    m7hbbr_04baa_odBoxOk 11
      ⟨233, 249, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_42 :
    m7hbbr_04baa_odBoxOk 11
      ⟨249, 265, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_43 :
    m7hbbr_04baa_odBoxOk 11
      ⟨265, 281, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_44 :
    m7hbbr_04baa_odBoxOk 11
      ⟨281, 297, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_45 :
    m7hbbr_04baa_odBoxOk 11
      ⟨297, 313, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_46 :
    m7hbbr_04baa_odBoxOk 11
      ⟨313, 329, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_47 :
    m7hbbr_04baa_odBoxOk 11
      ⟨329, 345, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_48 :
    m7hbbr_04baa_odBoxOk 11
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04baa_od11_49 :
    m7hbbr_04baa_odBoxOk 11
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_04baa_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04baa_pPos m7hbbr_04baa_pNeg m7hbbr_04baa_pPosCol m7hbbr_04baa_pNegCol
      32936 32948 87960 88005 64000 11
      48 1 12 1 m7hbbr_04baa_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04baa_od11_49 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
