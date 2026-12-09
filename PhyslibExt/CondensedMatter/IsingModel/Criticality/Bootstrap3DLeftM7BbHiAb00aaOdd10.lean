/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00aaCore

/-!
# Mixed Odd Chunk 10 for `[0.512,0.51275]x[1.365,1.366875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `m7bbhab_00aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00aa_od10_0 :
    m7bbhab_00aa_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_1 :
    m7bbhab_00aa_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_2 :
    m7bbhab_00aa_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_3 :
    m7bbhab_00aa_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_4 :
    m7bbhab_00aa_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_5 :
    m7bbhab_00aa_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_6 :
    m7bbhab_00aa_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_7 :
    m7bbhab_00aa_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_8 :
    m7bbhab_00aa_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_9 :
    m7bbhab_00aa_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_10 :
    m7bbhab_00aa_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_11 :
    m7bbhab_00aa_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_12 :
    m7bbhab_00aa_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_13 :
    m7bbhab_00aa_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_14 :
    m7bbhab_00aa_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_15 :
    m7bbhab_00aa_odBoxOk 10
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_16 :
    m7bbhab_00aa_odBoxOk 10
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_17 :
    m7bbhab_00aa_odBoxOk 10
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_18 :
    m7bbhab_00aa_odBoxOk 10
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_19 :
    m7bbhab_00aa_odBoxOk 10
      ⟨107, 109, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_20 :
    m7bbhab_00aa_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_21 :
    m7bbhab_00aa_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_22 :
    m7bbhab_00aa_odBoxOk 10
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_23 :
    m7bbhab_00aa_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_24 :
    m7bbhab_00aa_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_25 :
    m7bbhab_00aa_odBoxOk 10
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_26 :
    m7bbhab_00aa_odBoxOk 10
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_27 :
    m7bbhab_00aa_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_28 :
    m7bbhab_00aa_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_29 :
    m7bbhab_00aa_odBoxOk 10
      ⟨127, 131, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_30 :
    m7bbhab_00aa_odBoxOk 10
      ⟨131, 135, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_31 :
    m7bbhab_00aa_odBoxOk 10
      ⟨135, 139, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_32 :
    m7bbhab_00aa_odBoxOk 10
      ⟨139, 143, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_33 :
    m7bbhab_00aa_odBoxOk 10
      ⟨143, 147, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_34 :
    m7bbhab_00aa_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_35 :
    m7bbhab_00aa_odBoxOk 10
      ⟨151, 155, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_36 :
    m7bbhab_00aa_odBoxOk 10
      ⟨155, 159, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_37 :
    m7bbhab_00aa_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_38 :
    m7bbhab_00aa_odBoxOk 10
      ⟨163, 171, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_39 :
    m7bbhab_00aa_odBoxOk 10
      ⟨171, 179, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_40 :
    m7bbhab_00aa_odBoxOk 10
      ⟨179, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_41 :
    m7bbhab_00aa_odBoxOk 10
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_42 :
    m7bbhab_00aa_odBoxOk 10
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_43 :
    m7bbhab_00aa_odBoxOk 10
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_44 :
    m7bbhab_00aa_odBoxOk 10
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_45 :
    m7bbhab_00aa_odBoxOk 10
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_46 :
    m7bbhab_00aa_odBoxOk 10
      ⟨227, 243, 8, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_47 :
    m7bbhab_00aa_odBoxOk 10
      ⟨243, 259, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_48 :
    m7bbhab_00aa_odBoxOk 10
      ⟨259, 275, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_49 :
    m7bbhab_00aa_odBoxOk 10
      ⟨275, 291, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_50 :
    m7bbhab_00aa_odBoxOk 10
      ⟨291, 307, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_51 :
    m7bbhab_00aa_odBoxOk 10
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_52 :
    m7bbhab_00aa_odBoxOk 10
      ⟨323, 339, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_53 :
    m7bbhab_00aa_odBoxOk 10
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od10_54 :
    m7bbhab_00aa_odBoxOk 10
      ⟨355, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhab_00aa_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00aa_pPos m7bbhab_00aa_pNeg m7bbhab_00aa_pPosCol m7bbhab_00aa_pNegCol
      4096 4102 10920 10935 8000 10
      48 1 11 1 m7bbhab_00aa_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od10_54 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbhab_00aa_od11_0 :
    m7bbhab_00aa_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_1 :
    m7bbhab_00aa_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_2 :
    m7bbhab_00aa_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_3 :
    m7bbhab_00aa_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_4 :
    m7bbhab_00aa_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_5 :
    m7bbhab_00aa_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_6 :
    m7bbhab_00aa_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_7 :
    m7bbhab_00aa_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_8 :
    m7bbhab_00aa_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_9 :
    m7bbhab_00aa_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_10 :
    m7bbhab_00aa_odBoxOk 11
      ⟨53, 54, 4, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_11 :
    m7bbhab_00aa_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_12 :
    m7bbhab_00aa_odBoxOk 11
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_13 :
    m7bbhab_00aa_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_14 :
    m7bbhab_00aa_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_15 :
    m7bbhab_00aa_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_16 :
    m7bbhab_00aa_odBoxOk 11
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_17 :
    m7bbhab_00aa_odBoxOk 11
      ⟨30, 31, 2, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_18 :
    m7bbhab_00aa_odBoxOk 11
      ⟨31, 32, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_19 :
    m7bbhab_00aa_odBoxOk 11
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_20 :
    m7bbhab_00aa_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_21 :
    m7bbhab_00aa_odBoxOk 11
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_22 :
    m7bbhab_00aa_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_23 :
    m7bbhab_00aa_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_24 :
    m7bbhab_00aa_odBoxOk 11
      ⟨37, 38, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_25 :
    m7bbhab_00aa_odBoxOk 11
      ⟨19, 20, 1, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_26 :
    m7bbhab_00aa_odBoxOk 11
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_27 :
    m7bbhab_00aa_odBoxOk 11
      ⟨21, 22, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_28 :
    m7bbhab_00aa_odBoxOk 11
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_29 :
    m7bbhab_00aa_odBoxOk 11
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_30 :
    m7bbhab_00aa_odBoxOk 11
      ⟨24, 25, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_31 :
    m7bbhab_00aa_odBoxOk 11
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_32 :
    m7bbhab_00aa_odBoxOk 11
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_33 :
    m7bbhab_00aa_odBoxOk 11
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_34 :
    m7bbhab_00aa_odBoxOk 11
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_35 :
    m7bbhab_00aa_odBoxOk 11
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_36 :
    m7bbhab_00aa_odBoxOk 11
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_37 :
    m7bbhab_00aa_odBoxOk 11
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_38 :
    m7bbhab_00aa_odBoxOk 11
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_39 :
    m7bbhab_00aa_odBoxOk 11
      ⟨37, 39, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_40 :
    m7bbhab_00aa_odBoxOk 11
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_41 :
    m7bbhab_00aa_odBoxOk 11
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_42 :
    m7bbhab_00aa_odBoxOk 11
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00aa_od11_43 :
    m7bbhab_00aa_odBoxOk 11
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhab_00aa_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00aa_pPos m7bbhab_00aa_pNeg m7bbhab_00aa_pPosCol m7bbhab_00aa_pNegCol
      4096 4102 10920 10935 8000 11
      48 1 12 1 m7bbhab_00aa_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00aa_od11_43 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
