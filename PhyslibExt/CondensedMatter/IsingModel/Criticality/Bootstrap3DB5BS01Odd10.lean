/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS01Core

/-!
# Mixed Odd Chunk 10 for `[0.5177,0.5184]x[1.3915,1.392]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `b5bs_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bs_01_od10_0 :
    b5bs_01_odBoxOk 10
      ⟨44, 45, 4, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_1 :
    b5bs_01_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_2 :
    b5bs_01_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_3 :
    b5bs_01_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_4 :
    b5bs_01_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_5 :
    b5bs_01_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_6 :
    b5bs_01_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_7 :
    b5bs_01_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_8 :
    b5bs_01_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_9 :
    b5bs_01_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_10 :
    b5bs_01_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_11 :
    b5bs_01_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_12 :
    b5bs_01_odBoxOk 10
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_13 :
    b5bs_01_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_14 :
    b5bs_01_odBoxOk 10
      ⟨103, 105, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_15 :
    b5bs_01_odBoxOk 10
      ⟨105, 107, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_16 :
    b5bs_01_odBoxOk 10
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_17 :
    b5bs_01_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_18 :
    b5bs_01_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_19 :
    b5bs_01_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_20 :
    b5bs_01_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_21 :
    b5bs_01_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_22 :
    b5bs_01_odBoxOk 10
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_23 :
    b5bs_01_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_24 :
    b5bs_01_odBoxOk 10
      ⟨123, 127, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_25 :
    b5bs_01_odBoxOk 10
      ⟨127, 131, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_26 :
    b5bs_01_odBoxOk 10
      ⟨131, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_27 :
    b5bs_01_odBoxOk 10
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_28 :
    b5bs_01_odBoxOk 10
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_29 :
    b5bs_01_odBoxOk 10
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_30 :
    b5bs_01_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_31 :
    b5bs_01_odBoxOk 10
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_32 :
    b5bs_01_odBoxOk 10
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_33 :
    b5bs_01_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_34 :
    b5bs_01_odBoxOk 10
      ⟨163, 171, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_35 :
    b5bs_01_odBoxOk 10
      ⟨171, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_36 :
    b5bs_01_odBoxOk 10
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_37 :
    b5bs_01_odBoxOk 10
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_38 :
    b5bs_01_odBoxOk 10
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_39 :
    b5bs_01_odBoxOk 10
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_40 :
    b5bs_01_odBoxOk 10
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_41 :
    b5bs_01_odBoxOk 10
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_42 :
    b5bs_01_odBoxOk 10
      ⟨227, 235, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_43 :
    b5bs_01_odBoxOk 10
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_44 :
    b5bs_01_odBoxOk 10
      ⟨243, 259, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_45 :
    b5bs_01_odBoxOk 10
      ⟨259, 275, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_46 :
    b5bs_01_odBoxOk 10
      ⟨275, 291, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_47 :
    b5bs_01_odBoxOk 10
      ⟨291, 307, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_48 :
    b5bs_01_odBoxOk 10
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_49 :
    b5bs_01_odBoxOk 10
      ⟨323, 339, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_50 :
    b5bs_01_odBoxOk 10
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_51 :
    b5bs_01_odBoxOk 10
      ⟨710, 739, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od10_52 :
    b5bs_01_odBoxOk 10
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bs_01_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 10
      48 1 11 1 b5bs_01_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od10_52 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bs_01_od11_0 :
    b5bs_01_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_1 :
    b5bs_01_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_2 :
    b5bs_01_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_3 :
    b5bs_01_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_4 :
    b5bs_01_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_5 :
    b5bs_01_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_6 :
    b5bs_01_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_7 :
    b5bs_01_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_8 :
    b5bs_01_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_9 :
    b5bs_01_odBoxOk 11
      ⟨105, 107, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_10 :
    b5bs_01_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_11 :
    b5bs_01_odBoxOk 11
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_12 :
    b5bs_01_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_13 :
    b5bs_01_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_14 :
    b5bs_01_odBoxOk 11
      ⟨115, 117, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_15 :
    b5bs_01_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_16 :
    b5bs_01_odBoxOk 11
      ⟨119, 123, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_17 :
    b5bs_01_odBoxOk 11
      ⟨123, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_18 :
    b5bs_01_odBoxOk 11
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_19 :
    b5bs_01_odBoxOk 11
      ⟨131, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_20 :
    b5bs_01_odBoxOk 11
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_21 :
    b5bs_01_odBoxOk 11
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_22 :
    b5bs_01_odBoxOk 11
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_23 :
    b5bs_01_odBoxOk 11
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_24 :
    b5bs_01_odBoxOk 11
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_25 :
    b5bs_01_odBoxOk 11
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_26 :
    b5bs_01_odBoxOk 11
      ⟨159, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_27 :
    b5bs_01_odBoxOk 11
      ⟨163, 167, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_28 :
    b5bs_01_odBoxOk 11
      ⟨167, 175, 8, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_29 :
    b5bs_01_odBoxOk 11
      ⟨175, 183, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_30 :
    b5bs_01_odBoxOk 11
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_31 :
    b5bs_01_odBoxOk 11
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_32 :
    b5bs_01_odBoxOk 11
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_33 :
    b5bs_01_odBoxOk 11
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_34 :
    b5bs_01_odBoxOk 11
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_35 :
    b5bs_01_odBoxOk 11
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_36 :
    b5bs_01_odBoxOk 11
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_37 :
    b5bs_01_odBoxOk 11
      ⟨239, 247, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_38 :
    b5bs_01_odBoxOk 11
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_39 :
    b5bs_01_odBoxOk 11
      ⟨255, 263, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_40 :
    b5bs_01_odBoxOk 11
      ⟨263, 279, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_41 :
    b5bs_01_odBoxOk 11
      ⟨279, 295, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_42 :
    b5bs_01_odBoxOk 11
      ⟨295, 311, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_43 :
    b5bs_01_odBoxOk 11
      ⟨311, 327, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_44 :
    b5bs_01_odBoxOk 11
      ⟨327, 343, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_45 :
    b5bs_01_odBoxOk 11
      ⟨343, 359, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od11_46 :
    b5bs_01_odBoxOk 11
      ⟨359, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b5bs_01_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 11
      48 1 12 1 b5bs_01_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od11_46 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
