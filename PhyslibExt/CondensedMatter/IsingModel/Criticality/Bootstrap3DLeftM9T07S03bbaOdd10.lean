/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbaCore

/-!
# Mixed Odd Chunk 10 for `[0.516875,0.517]x[1.39775,1.397875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..12]` for `m9t07s_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bba_od10_0 :
    m9t07s_03bba_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_1 :
    m9t07s_03bba_odBoxOk 10
      ⟨89, 90, 8, 37, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_2 :
    m9t07s_03bba_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_3 :
    m9t07s_03bba_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_4 :
    m9t07s_03bba_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_5 :
    m9t07s_03bba_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_6 :
    m9t07s_03bba_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_7 :
    m9t07s_03bba_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_8 :
    m9t07s_03bba_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_9 :
    m9t07s_03bba_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_10 :
    m9t07s_03bba_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_11 :
    m9t07s_03bba_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_12 :
    m9t07s_03bba_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_13 :
    m9t07s_03bba_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_14 :
    m9t07s_03bba_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_15 :
    m9t07s_03bba_odBoxOk 10
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_16 :
    m9t07s_03bba_odBoxOk 10
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_17 :
    m9t07s_03bba_odBoxOk 10
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_18 :
    m9t07s_03bba_odBoxOk 10
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_19 :
    m9t07s_03bba_odBoxOk 10
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_20 :
    m9t07s_03bba_odBoxOk 10
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_21 :
    m9t07s_03bba_odBoxOk 10
      ⟨109, 110, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_22 :
    m9t07s_03bba_odBoxOk 10
      ⟨110, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_23 :
    m9t07s_03bba_odBoxOk 10
      ⟨111, 112, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_24 :
    m9t07s_03bba_odBoxOk 10
      ⟨112, 113, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_25 :
    m9t07s_03bba_odBoxOk 10
      ⟨113, 115, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_26 :
    m9t07s_03bba_odBoxOk 10
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_27 :
    m9t07s_03bba_odBoxOk 10
      ⟨117, 119, 8, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_28 :
    m9t07s_03bba_odBoxOk 10
      ⟨119, 121, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_29 :
    m9t07s_03bba_odBoxOk 10
      ⟨121, 123, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_30 :
    m9t07s_03bba_odBoxOk 10
      ⟨123, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_31 :
    m9t07s_03bba_odBoxOk 10
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_32 :
    m9t07s_03bba_odBoxOk 10
      ⟨127, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_33 :
    m9t07s_03bba_odBoxOk 10
      ⟨129, 131, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_34 :
    m9t07s_03bba_odBoxOk 10
      ⟨131, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_35 :
    m9t07s_03bba_odBoxOk 10
      ⟨133, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_36 :
    m9t07s_03bba_odBoxOk 10
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_37 :
    m9t07s_03bba_odBoxOk 10
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_38 :
    m9t07s_03bba_odBoxOk 10
      ⟨139, 143, 8, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_39 :
    m9t07s_03bba_odBoxOk 10
      ⟨143, 147, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_40 :
    m9t07s_03bba_odBoxOk 10
      ⟨147, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_41 :
    m9t07s_03bba_odBoxOk 10
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_42 :
    m9t07s_03bba_odBoxOk 10
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_43 :
    m9t07s_03bba_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_44 :
    m9t07s_03bba_odBoxOk 10
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_45 :
    m9t07s_03bba_odBoxOk 10
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_46 :
    m9t07s_03bba_odBoxOk 10
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_47 :
    m9t07s_03bba_odBoxOk 10
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_48 :
    m9t07s_03bba_odBoxOk 10
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_49 :
    m9t07s_03bba_odBoxOk 10
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_50 :
    m9t07s_03bba_odBoxOk 10
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_51 :
    m9t07s_03bba_odBoxOk 10
      ⟨191, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_52 :
    m9t07s_03bba_odBoxOk 10
      ⟨195, 203, 8, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_53 :
    m9t07s_03bba_odBoxOk 10
      ⟨203, 211, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_54 :
    m9t07s_03bba_odBoxOk 10
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_55 :
    m9t07s_03bba_odBoxOk 10
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_56 :
    m9t07s_03bba_odBoxOk 10
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_57 :
    m9t07s_03bba_odBoxOk 10
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_58 :
    m9t07s_03bba_odBoxOk 10
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_59 :
    m9t07s_03bba_odBoxOk 10
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_60 :
    m9t07s_03bba_odBoxOk 10
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_61 :
    m9t07s_03bba_odBoxOk 10
      ⟨267, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_62 :
    m9t07s_03bba_odBoxOk 10
      ⟨275, 283, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_63 :
    m9t07s_03bba_odBoxOk 10
      ⟨283, 291, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_64 :
    m9t07s_03bba_odBoxOk 10
      ⟨291, 299, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_65 :
    m9t07s_03bba_odBoxOk 10
      ⟨299, 307, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_66 :
    m9t07s_03bba_odBoxOk 10
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_67 :
    m9t07s_03bba_odBoxOk 10
      ⟨315, 331, 8, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_68 :
    m9t07s_03bba_odBoxOk 10
      ⟨331, 347, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_69 :
    m9t07s_03bba_odBoxOk 10
      ⟨347, 363, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_70 :
    m9t07s_03bba_odBoxOk 10
      ⟨726, 747, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od10_71 :
    m9t07s_03bba_odBoxOk 10
      ⟨747, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 10
      48 1 11 1 m9t07s_03bba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od10_71 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07s_03bba_od11_0 :
    m9t07s_03bba_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_1 :
    m9t07s_03bba_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_2 :
    m9t07s_03bba_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_3 :
    m9t07s_03bba_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_4 :
    m9t07s_03bba_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_5 :
    m9t07s_03bba_odBoxOk 11
      ⟨101, 102, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_6 :
    m9t07s_03bba_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_7 :
    m9t07s_03bba_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_8 :
    m9t07s_03bba_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_9 :
    m9t07s_03bba_odBoxOk 11
      ⟨105, 107, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_10 :
    m9t07s_03bba_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_11 :
    m9t07s_03bba_odBoxOk 11
      ⟨109, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_12 :
    m9t07s_03bba_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_13 :
    m9t07s_03bba_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_14 :
    m9t07s_03bba_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_15 :
    m9t07s_03bba_odBoxOk 11
      ⟨117, 121, 8, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_16 :
    m9t07s_03bba_odBoxOk 11
      ⟨121, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_17 :
    m9t07s_03bba_odBoxOk 11
      ⟨125, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_18 :
    m9t07s_03bba_odBoxOk 11
      ⟨129, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_19 :
    m9t07s_03bba_odBoxOk 11
      ⟨133, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_20 :
    m9t07s_03bba_odBoxOk 11
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_21 :
    m9t07s_03bba_odBoxOk 11
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_22 :
    m9t07s_03bba_odBoxOk 11
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_23 :
    m9t07s_03bba_odBoxOk 11
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_24 :
    m9t07s_03bba_odBoxOk 11
      ⟨153, 161, 8, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_25 :
    m9t07s_03bba_odBoxOk 11
      ⟨161, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_26 :
    m9t07s_03bba_odBoxOk 11
      ⟨169, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_27 :
    m9t07s_03bba_odBoxOk 11
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_28 :
    m9t07s_03bba_odBoxOk 11
      ⟨185, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_29 :
    m9t07s_03bba_odBoxOk 11
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_30 :
    m9t07s_03bba_odBoxOk 11
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_31 :
    m9t07s_03bba_odBoxOk 11
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_32 :
    m9t07s_03bba_odBoxOk 11
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_33 :
    m9t07s_03bba_odBoxOk 11
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_34 :
    m9t07s_03bba_odBoxOk 11
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_35 :
    m9t07s_03bba_odBoxOk 11
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_36 :
    m9t07s_03bba_odBoxOk 11
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_37 :
    m9t07s_03bba_odBoxOk 11
      ⟨257, 273, 8, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_38 :
    m9t07s_03bba_odBoxOk 11
      ⟨273, 289, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_39 :
    m9t07s_03bba_odBoxOk 11
      ⟨289, 305, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_40 :
    m9t07s_03bba_odBoxOk 11
      ⟨305, 321, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_41 :
    m9t07s_03bba_odBoxOk 11
      ⟨321, 337, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_42 :
    m9t07s_03bba_odBoxOk 11
      ⟨337, 353, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_43 :
    m9t07s_03bba_odBoxOk 11
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od11_44 :
    m9t07s_03bba_odBoxOk 11
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 11
      48 1 12 1 m9t07s_03bba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od11_44 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07s_03bba_od12_0 :
    m9t07s_03bba_odBoxOk 12
      ⟨52, 53, 4, 35, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_1 :
    m9t07s_03bba_odBoxOk 12
      ⟨53, 54, 4, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_2 :
    m9t07s_03bba_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_3 :
    m9t07s_03bba_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_4 :
    m9t07s_03bba_odBoxOk 12
      ⟨55, 56, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_5 :
    m9t07s_03bba_odBoxOk 12
      ⟨56, 57, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_6 :
    m9t07s_03bba_odBoxOk 12
      ⟨57, 58, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_7 :
    m9t07s_03bba_odBoxOk 12
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_8 :
    m9t07s_03bba_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_9 :
    m9t07s_03bba_odBoxOk 12
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_10 :
    m9t07s_03bba_odBoxOk 12
      ⟨61, 62, 4, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_11 :
    m9t07s_03bba_odBoxOk 12
      ⟨62, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_12 :
    m9t07s_03bba_odBoxOk 12
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_13 :
    m9t07s_03bba_odBoxOk 12
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_14 :
    m9t07s_03bba_odBoxOk 12
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_15 :
    m9t07s_03bba_odBoxOk 12
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_16 :
    m9t07s_03bba_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_17 :
    m9t07s_03bba_odBoxOk 12
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_18 :
    m9t07s_03bba_odBoxOk 12
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_19 :
    m9t07s_03bba_odBoxOk 12
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_20 :
    m9t07s_03bba_odBoxOk 12
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_21 :
    m9t07s_03bba_odBoxOk 12
      ⟨36, 37, 2, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_22 :
    m9t07s_03bba_odBoxOk 12
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_23 :
    m9t07s_03bba_odBoxOk 12
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_24 :
    m9t07s_03bba_odBoxOk 12
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_25 :
    m9t07s_03bba_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_26 :
    m9t07s_03bba_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_27 :
    m9t07s_03bba_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_28 :
    m9t07s_03bba_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_29 :
    m9t07s_03bba_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_30 :
    m9t07s_03bba_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_31 :
    m9t07s_03bba_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_32 :
    m9t07s_03bba_odBoxOk 12
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_33 :
    m9t07s_03bba_odBoxOk 12
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_34 :
    m9t07s_03bba_odBoxOk 12
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_35 :
    m9t07s_03bba_odBoxOk 12
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_36 :
    m9t07s_03bba_odBoxOk 12
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_37 :
    m9t07s_03bba_odBoxOk 12
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_38 :
    m9t07s_03bba_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_39 :
    m9t07s_03bba_odBoxOk 12
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_40 :
    m9t07s_03bba_odBoxOk 12
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_41 :
    m9t07s_03bba_odBoxOk 12
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_42 :
    m9t07s_03bba_odBoxOk 12
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_43 :
    m9t07s_03bba_odBoxOk 12
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_44 :
    m9t07s_03bba_odBoxOk 12
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_45 :
    m9t07s_03bba_odBoxOk 12
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_46 :
    m9t07s_03bba_odBoxOk 12
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_47 :
    m9t07s_03bba_odBoxOk 12
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_48 :
    m9t07s_03bba_odBoxOk 12
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_49 :
    m9t07s_03bba_odBoxOk 12
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_50 :
    m9t07s_03bba_odBoxOk 12
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_51 :
    m9t07s_03bba_odBoxOk 12
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_52 :
    m9t07s_03bba_odBoxOk 12
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od12_53 :
    m9t07s_03bba_odBoxOk 12
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 12
      48 1 13 1 m9t07s_03bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od12_53 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
