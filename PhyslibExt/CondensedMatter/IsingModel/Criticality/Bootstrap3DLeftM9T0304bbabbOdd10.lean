/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbabbCore

/-!
# Mixed Odd Chunk 10 for `[0.516875,0.517]x[1.388125,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..12]` for `m9t03_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04bbabb_od10_0 :
    m9t03_04bbabb_odBoxOk 10
      ⟨44, 45, 4, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_1 :
    m9t03_04bbabb_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_2 :
    m9t03_04bbabb_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_3 :
    m9t03_04bbabb_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_4 :
    m9t03_04bbabb_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_5 :
    m9t03_04bbabb_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_6 :
    m9t03_04bbabb_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_7 :
    m9t03_04bbabb_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_8 :
    m9t03_04bbabb_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_9 :
    m9t03_04bbabb_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_10 :
    m9t03_04bbabb_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_11 :
    m9t03_04bbabb_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_12 :
    m9t03_04bbabb_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_13 :
    m9t03_04bbabb_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_14 :
    m9t03_04bbabb_odBoxOk 10
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_15 :
    m9t03_04bbabb_odBoxOk 10
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_16 :
    m9t03_04bbabb_odBoxOk 10
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_17 :
    m9t03_04bbabb_odBoxOk 10
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_18 :
    m9t03_04bbabb_odBoxOk 10
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_19 :
    m9t03_04bbabb_odBoxOk 10
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_20 :
    m9t03_04bbabb_odBoxOk 10
      ⟨109, 111, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_21 :
    m9t03_04bbabb_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_22 :
    m9t03_04bbabb_odBoxOk 10
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_23 :
    m9t03_04bbabb_odBoxOk 10
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_24 :
    m9t03_04bbabb_odBoxOk 10
      ⟨117, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_25 :
    m9t03_04bbabb_odBoxOk 10
      ⟨119, 121, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_26 :
    m9t03_04bbabb_odBoxOk 10
      ⟨121, 123, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_27 :
    m9t03_04bbabb_odBoxOk 10
      ⟨123, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_28 :
    m9t03_04bbabb_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_29 :
    m9t03_04bbabb_odBoxOk 10
      ⟨127, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_30 :
    m9t03_04bbabb_odBoxOk 10
      ⟨129, 131, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_31 :
    m9t03_04bbabb_odBoxOk 10
      ⟨131, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_32 :
    m9t03_04bbabb_odBoxOk 10
      ⟨133, 137, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_33 :
    m9t03_04bbabb_odBoxOk 10
      ⟨137, 141, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_34 :
    m9t03_04bbabb_odBoxOk 10
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_35 :
    m9t03_04bbabb_odBoxOk 10
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_36 :
    m9t03_04bbabb_odBoxOk 10
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_37 :
    m9t03_04bbabb_odBoxOk 10
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_38 :
    m9t03_04bbabb_odBoxOk 10
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_39 :
    m9t03_04bbabb_odBoxOk 10
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_40 :
    m9t03_04bbabb_odBoxOk 10
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_41 :
    m9t03_04bbabb_odBoxOk 10
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_42 :
    m9t03_04bbabb_odBoxOk 10
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_43 :
    m9t03_04bbabb_odBoxOk 10
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_44 :
    m9t03_04bbabb_odBoxOk 10
      ⟨181, 185, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_45 :
    m9t03_04bbabb_odBoxOk 10
      ⟨185, 193, 8, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_46 :
    m9t03_04bbabb_odBoxOk 10
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_47 :
    m9t03_04bbabb_odBoxOk 10
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_48 :
    m9t03_04bbabb_odBoxOk 10
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_49 :
    m9t03_04bbabb_odBoxOk 10
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_50 :
    m9t03_04bbabb_odBoxOk 10
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_51 :
    m9t03_04bbabb_odBoxOk 10
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_52 :
    m9t03_04bbabb_odBoxOk 10
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_53 :
    m9t03_04bbabb_odBoxOk 10
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_54 :
    m9t03_04bbabb_odBoxOk 10
      ⟨257, 265, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_55 :
    m9t03_04bbabb_odBoxOk 10
      ⟨265, 273, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_56 :
    m9t03_04bbabb_odBoxOk 10
      ⟨273, 281, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_57 :
    m9t03_04bbabb_odBoxOk 10
      ⟨281, 289, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_58 :
    m9t03_04bbabb_odBoxOk 10
      ⟨289, 297, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_59 :
    m9t03_04bbabb_odBoxOk 10
      ⟨297, 313, 8, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_60 :
    m9t03_04bbabb_odBoxOk 10
      ⟨313, 329, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_61 :
    m9t03_04bbabb_odBoxOk 10
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_62 :
    m9t03_04bbabb_odBoxOk 10
      ⟨345, 361, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_63 :
    m9t03_04bbabb_odBoxOk 10
      ⟨722, 745, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od10_64 :
    m9t03_04bbabb_odBoxOk 10
      ⟨745, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04bbabb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 10
      48 1 11 1 m9t03_04bbabb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od10_64 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04bbabb_od11_0 :
    m9t03_04bbabb_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_1 :
    m9t03_04bbabb_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_2 :
    m9t03_04bbabb_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_3 :
    m9t03_04bbabb_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_4 :
    m9t03_04bbabb_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_5 :
    m9t03_04bbabb_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_6 :
    m9t03_04bbabb_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_7 :
    m9t03_04bbabb_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_8 :
    m9t03_04bbabb_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_9 :
    m9t03_04bbabb_odBoxOk 11
      ⟨105, 107, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_10 :
    m9t03_04bbabb_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_11 :
    m9t03_04bbabb_odBoxOk 11
      ⟨109, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_12 :
    m9t03_04bbabb_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_13 :
    m9t03_04bbabb_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_14 :
    m9t03_04bbabb_odBoxOk 11
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_15 :
    m9t03_04bbabb_odBoxOk 11
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_16 :
    m9t03_04bbabb_odBoxOk 11
      ⟨119, 123, 8, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_17 :
    m9t03_04bbabb_odBoxOk 11
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_18 :
    m9t03_04bbabb_odBoxOk 11
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_19 :
    m9t03_04bbabb_odBoxOk 11
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_20 :
    m9t03_04bbabb_odBoxOk 11
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_21 :
    m9t03_04bbabb_odBoxOk 11
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_22 :
    m9t03_04bbabb_odBoxOk 11
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_23 :
    m9t03_04bbabb_odBoxOk 11
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_24 :
    m9t03_04bbabb_odBoxOk 11
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_25 :
    m9t03_04bbabb_odBoxOk 11
      ⟨155, 159, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_26 :
    m9t03_04bbabb_odBoxOk 11
      ⟨159, 167, 8, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_27 :
    m9t03_04bbabb_odBoxOk 11
      ⟨167, 175, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_28 :
    m9t03_04bbabb_odBoxOk 11
      ⟨175, 183, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_29 :
    m9t03_04bbabb_odBoxOk 11
      ⟨183, 191, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_30 :
    m9t03_04bbabb_odBoxOk 11
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_31 :
    m9t03_04bbabb_odBoxOk 11
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_32 :
    m9t03_04bbabb_odBoxOk 11
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_33 :
    m9t03_04bbabb_odBoxOk 11
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_34 :
    m9t03_04bbabb_odBoxOk 11
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_35 :
    m9t03_04bbabb_odBoxOk 11
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_36 :
    m9t03_04bbabb_odBoxOk 11
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_37 :
    m9t03_04bbabb_odBoxOk 11
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_38 :
    m9t03_04bbabb_odBoxOk 11
      ⟨255, 263, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_39 :
    m9t03_04bbabb_odBoxOk 11
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_40 :
    m9t03_04bbabb_odBoxOk 11
      ⟨271, 287, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_41 :
    m9t03_04bbabb_odBoxOk 11
      ⟨287, 303, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_42 :
    m9t03_04bbabb_odBoxOk 11
      ⟨303, 319, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_43 :
    m9t03_04bbabb_odBoxOk 11
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_44 :
    m9t03_04bbabb_odBoxOk 11
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_45 :
    m9t03_04bbabb_odBoxOk 11
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od11_46 :
    m9t03_04bbabb_odBoxOk 11
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04bbabb_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 11
      48 1 12 1 m9t03_04bbabb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od11_46 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04bbabb_od12_0 :
    m9t03_04bbabb_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_1 :
    m9t03_04bbabb_odBoxOk 12
      ⟨53, 54, 4, 35, 11, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_2 :
    m9t03_04bbabb_odBoxOk 12
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_3 :
    m9t03_04bbabb_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_4 :
    m9t03_04bbabb_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_5 :
    m9t03_04bbabb_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_6 :
    m9t03_04bbabb_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_7 :
    m9t03_04bbabb_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_8 :
    m9t03_04bbabb_odBoxOk 12
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_9 :
    m9t03_04bbabb_odBoxOk 12
      ⟨61, 62, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_10 :
    m9t03_04bbabb_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_11 :
    m9t03_04bbabb_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_12 :
    m9t03_04bbabb_odBoxOk 12
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_13 :
    m9t03_04bbabb_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_14 :
    m9t03_04bbabb_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_15 :
    m9t03_04bbabb_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_16 :
    m9t03_04bbabb_odBoxOk 12
      ⟨34, 35, 2, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_17 :
    m9t03_04bbabb_odBoxOk 12
      ⟨35, 36, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_18 :
    m9t03_04bbabb_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_19 :
    m9t03_04bbabb_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_20 :
    m9t03_04bbabb_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_21 :
    m9t03_04bbabb_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_22 :
    m9t03_04bbabb_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_23 :
    m9t03_04bbabb_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_24 :
    m9t03_04bbabb_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_25 :
    m9t03_04bbabb_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_26 :
    m9t03_04bbabb_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_27 :
    m9t03_04bbabb_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_28 :
    m9t03_04bbabb_odBoxOk 12
      ⟨23, 24, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_29 :
    m9t03_04bbabb_odBoxOk 12
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_30 :
    m9t03_04bbabb_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_31 :
    m9t03_04bbabb_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_32 :
    m9t03_04bbabb_odBoxOk 12
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_33 :
    m9t03_04bbabb_odBoxOk 12
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_34 :
    m9t03_04bbabb_odBoxOk 12
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_35 :
    m9t03_04bbabb_odBoxOk 12
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_36 :
    m9t03_04bbabb_odBoxOk 12
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_37 :
    m9t03_04bbabb_odBoxOk 12
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_38 :
    m9t03_04bbabb_odBoxOk 12
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_39 :
    m9t03_04bbabb_odBoxOk 12
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_40 :
    m9t03_04bbabb_odBoxOk 12
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_41 :
    m9t03_04bbabb_odBoxOk 12
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_42 :
    m9t03_04bbabb_odBoxOk 12
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_43 :
    m9t03_04bbabb_odBoxOk 12
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_44 :
    m9t03_04bbabb_odBoxOk 12
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_45 :
    m9t03_04bbabb_odBoxOk 12
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_46 :
    m9t03_04bbabb_odBoxOk 12
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od12_47 :
    m9t03_04bbabb_odBoxOk 12
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04bbabb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 12
      48 1 13 1 m9t03_04bbabb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od12_47 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
