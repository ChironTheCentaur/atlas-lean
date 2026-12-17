/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R6B03Core

/-!
# Mixed Odd Chunk 10 for `[0.51805,0.5184]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..12]` for `b6r6b_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r6b_03_od10_0 :
    b6r6b_03_odBoxOk 10
      ⟨44, 45, 4, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_1 :
    b6r6b_03_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_2 :
    b6r6b_03_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_3 :
    b6r6b_03_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_4 :
    b6r6b_03_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_5 :
    b6r6b_03_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_6 :
    b6r6b_03_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_7 :
    b6r6b_03_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_8 :
    b6r6b_03_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_9 :
    b6r6b_03_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_10 :
    b6r6b_03_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_11 :
    b6r6b_03_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_12 :
    b6r6b_03_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_13 :
    b6r6b_03_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_14 :
    b6r6b_03_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_15 :
    b6r6b_03_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_16 :
    b6r6b_03_odBoxOk 10
      ⟨105, 107, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_17 :
    b6r6b_03_odBoxOk 10
      ⟨107, 109, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_18 :
    b6r6b_03_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_19 :
    b6r6b_03_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_20 :
    b6r6b_03_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_21 :
    b6r6b_03_odBoxOk 10
      ⟨115, 117, 8, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_22 :
    b6r6b_03_odBoxOk 10
      ⟨117, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_23 :
    b6r6b_03_odBoxOk 10
      ⟨119, 121, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_24 :
    b6r6b_03_odBoxOk 10
      ⟨121, 123, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_25 :
    b6r6b_03_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_26 :
    b6r6b_03_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_27 :
    b6r6b_03_odBoxOk 10
      ⟨127, 131, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_28 :
    b6r6b_03_odBoxOk 10
      ⟨131, 135, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_29 :
    b6r6b_03_odBoxOk 10
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_30 :
    b6r6b_03_odBoxOk 10
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_31 :
    b6r6b_03_odBoxOk 10
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_32 :
    b6r6b_03_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_33 :
    b6r6b_03_odBoxOk 10
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_34 :
    b6r6b_03_odBoxOk 10
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_35 :
    b6r6b_03_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_36 :
    b6r6b_03_odBoxOk 10
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_37 :
    b6r6b_03_odBoxOk 10
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_38 :
    b6r6b_03_odBoxOk 10
      ⟨171, 179, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_39 :
    b6r6b_03_odBoxOk 10
      ⟨179, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_40 :
    b6r6b_03_odBoxOk 10
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_41 :
    b6r6b_03_odBoxOk 10
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_42 :
    b6r6b_03_odBoxOk 10
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_43 :
    b6r6b_03_odBoxOk 10
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_44 :
    b6r6b_03_odBoxOk 10
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_45 :
    b6r6b_03_odBoxOk 10
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_46 :
    b6r6b_03_odBoxOk 10
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_47 :
    b6r6b_03_odBoxOk 10
      ⟨243, 251, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_48 :
    b6r6b_03_odBoxOk 10
      ⟨251, 259, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_49 :
    b6r6b_03_odBoxOk 10
      ⟨259, 267, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_50 :
    b6r6b_03_odBoxOk 10
      ⟨267, 283, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_51 :
    b6r6b_03_odBoxOk 10
      ⟨283, 299, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_52 :
    b6r6b_03_odBoxOk 10
      ⟨299, 315, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_53 :
    b6r6b_03_odBoxOk 10
      ⟨315, 331, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_54 :
    b6r6b_03_odBoxOk 10
      ⟨331, 347, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_55 :
    b6r6b_03_odBoxOk 10
      ⟨347, 363, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od10_56 :
    b6r6b_03_odBoxOk 10
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r6b_03_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_pPos b6r6b_03_pNeg b6r6b_03_pPosCol b6r6b_03_pNegCol
      10361 10368 27996 27998 20000 10
      48 1 11 1 b6r6b_03_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od10_56 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r6b_03_od11_0 :
    b6r6b_03_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_1 :
    b6r6b_03_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_2 :
    b6r6b_03_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_3 :
    b6r6b_03_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_4 :
    b6r6b_03_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_5 :
    b6r6b_03_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_6 :
    b6r6b_03_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_7 :
    b6r6b_03_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_8 :
    b6r6b_03_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_9 :
    b6r6b_03_odBoxOk 11
      ⟨105, 107, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_10 :
    b6r6b_03_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_11 :
    b6r6b_03_odBoxOk 11
      ⟨109, 111, 8, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_12 :
    b6r6b_03_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_13 :
    b6r6b_03_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_14 :
    b6r6b_03_odBoxOk 11
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_15 :
    b6r6b_03_odBoxOk 11
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_16 :
    b6r6b_03_odBoxOk 11
      ⟨119, 123, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_17 :
    b6r6b_03_odBoxOk 11
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_18 :
    b6r6b_03_odBoxOk 11
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_19 :
    b6r6b_03_odBoxOk 11
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_20 :
    b6r6b_03_odBoxOk 11
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_21 :
    b6r6b_03_odBoxOk 11
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_22 :
    b6r6b_03_odBoxOk 11
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_23 :
    b6r6b_03_odBoxOk 11
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_24 :
    b6r6b_03_odBoxOk 11
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_25 :
    b6r6b_03_odBoxOk 11
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_26 :
    b6r6b_03_odBoxOk 11
      ⟨159, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_27 :
    b6r6b_03_odBoxOk 11
      ⟨163, 171, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_28 :
    b6r6b_03_odBoxOk 11
      ⟨171, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_29 :
    b6r6b_03_odBoxOk 11
      ⟨179, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_30 :
    b6r6b_03_odBoxOk 11
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_31 :
    b6r6b_03_odBoxOk 11
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_32 :
    b6r6b_03_odBoxOk 11
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_33 :
    b6r6b_03_odBoxOk 11
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_34 :
    b6r6b_03_odBoxOk 11
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_35 :
    b6r6b_03_odBoxOk 11
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_36 :
    b6r6b_03_odBoxOk 11
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_37 :
    b6r6b_03_odBoxOk 11
      ⟨243, 251, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_38 :
    b6r6b_03_odBoxOk 11
      ⟨251, 259, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_39 :
    b6r6b_03_odBoxOk 11
      ⟨259, 267, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_40 :
    b6r6b_03_odBoxOk 11
      ⟨267, 283, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_41 :
    b6r6b_03_odBoxOk 11
      ⟨283, 299, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_42 :
    b6r6b_03_odBoxOk 11
      ⟨299, 315, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_43 :
    b6r6b_03_odBoxOk 11
      ⟨315, 331, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_44 :
    b6r6b_03_odBoxOk 11
      ⟨331, 347, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_45 :
    b6r6b_03_odBoxOk 11
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od11_46 :
    b6r6b_03_odBoxOk 11
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r6b_03_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_pPos b6r6b_03_pNeg b6r6b_03_pPosCol b6r6b_03_pNegCol
      10361 10368 27996 27998 20000 11
      48 1 12 1 b6r6b_03_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od11_46 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r6b_03_od12_0 :
    b6r6b_03_odBoxOk 12
      ⟨52, 53, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_1 :
    b6r6b_03_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_2 :
    b6r6b_03_odBoxOk 12
      ⟨54, 55, 4, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_3 :
    b6r6b_03_odBoxOk 12
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_4 :
    b6r6b_03_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_5 :
    b6r6b_03_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_6 :
    b6r6b_03_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_7 :
    b6r6b_03_odBoxOk 12
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_8 :
    b6r6b_03_odBoxOk 12
      ⟨60, 61, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_9 :
    b6r6b_03_odBoxOk 12
      ⟨61, 62, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_10 :
    b6r6b_03_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_11 :
    b6r6b_03_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_12 :
    b6r6b_03_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_13 :
    b6r6b_03_odBoxOk 12
      ⟨65, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_14 :
    b6r6b_03_odBoxOk 12
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_15 :
    b6r6b_03_odBoxOk 12
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_16 :
    b6r6b_03_odBoxOk 12
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_17 :
    b6r6b_03_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_18 :
    b6r6b_03_odBoxOk 12
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_19 :
    b6r6b_03_odBoxOk 12
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_20 :
    b6r6b_03_odBoxOk 12
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_21 :
    b6r6b_03_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_22 :
    b6r6b_03_odBoxOk 12
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_23 :
    b6r6b_03_odBoxOk 12
      ⟨85, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_24 :
    b6r6b_03_odBoxOk 12
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_25 :
    b6r6b_03_odBoxOk 12
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_26 :
    b6r6b_03_odBoxOk 12
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_27 :
    b6r6b_03_odBoxOk 12
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_28 :
    b6r6b_03_odBoxOk 12
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_29 :
    b6r6b_03_odBoxOk 12
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_30 :
    b6r6b_03_odBoxOk 12
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_31 :
    b6r6b_03_odBoxOk 12
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_32 :
    b6r6b_03_odBoxOk 12
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_33 :
    b6r6b_03_odBoxOk 12
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_34 :
    b6r6b_03_odBoxOk 12
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_35 :
    b6r6b_03_odBoxOk 12
      ⟨133, 141, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_36 :
    b6r6b_03_odBoxOk 12
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_37 :
    b6r6b_03_odBoxOk 12
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_38 :
    b6r6b_03_odBoxOk 12
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_39 :
    b6r6b_03_odBoxOk 12
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_40 :
    b6r6b_03_odBoxOk 12
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od12_41 :
    b6r6b_03_odBoxOk 12
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r6b_03_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_pPos b6r6b_03_pNeg b6r6b_03_pPosCol b6r6b_03_pNegCol
      10361 10368 27996 27998 20000 12
      48 1 13 1 b6r6b_03_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_od12_41 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
