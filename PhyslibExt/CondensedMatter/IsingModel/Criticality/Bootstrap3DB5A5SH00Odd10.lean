/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5SH00Core

/-!
# Mixed Odd Chunk 10 for `[0.517,0.51735]x[1.382083,1.382792]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `b5a5sh_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5a5sh_00_od10_0 :
    b5a5sh_00_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_1 :
    b5a5sh_00_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_2 :
    b5a5sh_00_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_3 :
    b5a5sh_00_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_4 :
    b5a5sh_00_odBoxOk 10
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_5 :
    b5a5sh_00_odBoxOk 10
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_6 :
    b5a5sh_00_odBoxOk 10
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_7 :
    b5a5sh_00_odBoxOk 10
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_8 :
    b5a5sh_00_odBoxOk 10
      ⟨96, 97, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_9 :
    b5a5sh_00_odBoxOk 10
      ⟨97, 98, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_10 :
    b5a5sh_00_odBoxOk 10
      ⟨98, 99, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_11 :
    b5a5sh_00_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_12 :
    b5a5sh_00_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_13 :
    b5a5sh_00_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_14 :
    b5a5sh_00_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_15 :
    b5a5sh_00_odBoxOk 10
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_16 :
    b5a5sh_00_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_17 :
    b5a5sh_00_odBoxOk 10
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_18 :
    b5a5sh_00_odBoxOk 10
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_19 :
    b5a5sh_00_odBoxOk 10
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_20 :
    b5a5sh_00_odBoxOk 10
      ⟨108, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_21 :
    b5a5sh_00_odBoxOk 10
      ⟨109, 111, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_22 :
    b5a5sh_00_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_23 :
    b5a5sh_00_odBoxOk 10
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_24 :
    b5a5sh_00_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_25 :
    b5a5sh_00_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_26 :
    b5a5sh_00_odBoxOk 10
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_27 :
    b5a5sh_00_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_28 :
    b5a5sh_00_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_29 :
    b5a5sh_00_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_30 :
    b5a5sh_00_odBoxOk 10
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_31 :
    b5a5sh_00_odBoxOk 10
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_32 :
    b5a5sh_00_odBoxOk 10
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_33 :
    b5a5sh_00_odBoxOk 10
      ⟨133, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_34 :
    b5a5sh_00_odBoxOk 10
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_35 :
    b5a5sh_00_odBoxOk 10
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_36 :
    b5a5sh_00_odBoxOk 10
      ⟨139, 143, 8, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_37 :
    b5a5sh_00_odBoxOk 10
      ⟨143, 147, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_38 :
    b5a5sh_00_odBoxOk 10
      ⟨147, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_39 :
    b5a5sh_00_odBoxOk 10
      ⟨151, 155, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_40 :
    b5a5sh_00_odBoxOk 10
      ⟨155, 159, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_41 :
    b5a5sh_00_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_42 :
    b5a5sh_00_odBoxOk 10
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_43 :
    b5a5sh_00_odBoxOk 10
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_44 :
    b5a5sh_00_odBoxOk 10
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_45 :
    b5a5sh_00_odBoxOk 10
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_46 :
    b5a5sh_00_odBoxOk 10
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_47 :
    b5a5sh_00_odBoxOk 10
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_48 :
    b5a5sh_00_odBoxOk 10
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_49 :
    b5a5sh_00_odBoxOk 10
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_50 :
    b5a5sh_00_odBoxOk 10
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_51 :
    b5a5sh_00_odBoxOk 10
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_52 :
    b5a5sh_00_odBoxOk 10
      ⟨203, 207, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_53 :
    b5a5sh_00_odBoxOk 10
      ⟨207, 211, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_54 :
    b5a5sh_00_odBoxOk 10
      ⟨211, 219, 8, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_55 :
    b5a5sh_00_odBoxOk 10
      ⟨219, 227, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_56 :
    b5a5sh_00_odBoxOk 10
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_57 :
    b5a5sh_00_odBoxOk 10
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_58 :
    b5a5sh_00_odBoxOk 10
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_59 :
    b5a5sh_00_odBoxOk 10
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_60 :
    b5a5sh_00_odBoxOk 10
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_61 :
    b5a5sh_00_odBoxOk 10
      ⟨267, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_62 :
    b5a5sh_00_odBoxOk 10
      ⟨275, 283, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_63 :
    b5a5sh_00_odBoxOk 10
      ⟨283, 291, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_64 :
    b5a5sh_00_odBoxOk 10
      ⟨291, 299, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_65 :
    b5a5sh_00_odBoxOk 10
      ⟨299, 307, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_66 :
    b5a5sh_00_odBoxOk 10
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_67 :
    b5a5sh_00_odBoxOk 10
      ⟨315, 323, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_68 :
    b5a5sh_00_odBoxOk 10
      ⟨323, 331, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_69 :
    b5a5sh_00_odBoxOk 10
      ⟨331, 339, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_70 :
    b5a5sh_00_odBoxOk 10
      ⟨339, 347, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_71 :
    b5a5sh_00_odBoxOk 10
      ⟨347, 363, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_72 :
    b5a5sh_00_odBoxOk 10
      ⟨726, 747, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od10_73 :
    b5a5sh_00_odBoxOk 10
      ⟨747, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5a5sh_00_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 10
      48 1 11 1 b5a5sh_00_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od10_73 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5a5sh_00_od11_0 :
    b5a5sh_00_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_1 :
    b5a5sh_00_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_2 :
    b5a5sh_00_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_3 :
    b5a5sh_00_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_4 :
    b5a5sh_00_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_5 :
    b5a5sh_00_odBoxOk 11
      ⟨101, 102, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_6 :
    b5a5sh_00_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_7 :
    b5a5sh_00_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_8 :
    b5a5sh_00_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_9 :
    b5a5sh_00_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_10 :
    b5a5sh_00_odBoxOk 11
      ⟨53, 54, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_11 :
    b5a5sh_00_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_12 :
    b5a5sh_00_odBoxOk 11
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_13 :
    b5a5sh_00_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_14 :
    b5a5sh_00_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_15 :
    b5a5sh_00_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_16 :
    b5a5sh_00_odBoxOk 11
      ⟨59, 60, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_17 :
    b5a5sh_00_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_18 :
    b5a5sh_00_odBoxOk 11
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_19 :
    b5a5sh_00_odBoxOk 11
      ⟨31, 32, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_20 :
    b5a5sh_00_odBoxOk 11
      ⟨32, 33, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_21 :
    b5a5sh_00_odBoxOk 11
      ⟨33, 34, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_22 :
    b5a5sh_00_odBoxOk 11
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_23 :
    b5a5sh_00_odBoxOk 11
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_24 :
    b5a5sh_00_odBoxOk 11
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_25 :
    b5a5sh_00_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_26 :
    b5a5sh_00_odBoxOk 11
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_27 :
    b5a5sh_00_odBoxOk 11
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_28 :
    b5a5sh_00_odBoxOk 11
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_29 :
    b5a5sh_00_odBoxOk 11
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_30 :
    b5a5sh_00_odBoxOk 11
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_31 :
    b5a5sh_00_odBoxOk 11
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_32 :
    b5a5sh_00_odBoxOk 11
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_33 :
    b5a5sh_00_odBoxOk 11
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_34 :
    b5a5sh_00_odBoxOk 11
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_35 :
    b5a5sh_00_odBoxOk 11
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_36 :
    b5a5sh_00_odBoxOk 11
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_37 :
    b5a5sh_00_odBoxOk 11
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_38 :
    b5a5sh_00_odBoxOk 11
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_39 :
    b5a5sh_00_odBoxOk 11
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_40 :
    b5a5sh_00_odBoxOk 11
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_41 :
    b5a5sh_00_odBoxOk 11
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_42 :
    b5a5sh_00_odBoxOk 11
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_43 :
    b5a5sh_00_odBoxOk 11
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_44 :
    b5a5sh_00_odBoxOk 11
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_45 :
    b5a5sh_00_odBoxOk 11
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_46 :
    b5a5sh_00_odBoxOk 11
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_47 :
    b5a5sh_00_odBoxOk 11
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_48 :
    b5a5sh_00_odBoxOk 11
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_49 :
    b5a5sh_00_odBoxOk 11
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_50 :
    b5a5sh_00_odBoxOk 11
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od11_51 :
    b5a5sh_00_odBoxOk 11
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5a5sh_00_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 11
      48 1 12 1 b5a5sh_00_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od11_51 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
