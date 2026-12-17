/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbaCore

/-!
# Mixed Odd Chunk 9 for `[0.5177,0.51805]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `b3b_09bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbbba_od9_0 :
    b3b_09bbbba_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_1 :
    b3b_09bbbba_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_2 :
    b3b_09bbbba_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_3 :
    b3b_09bbbba_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_4 :
    b3b_09bbbba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_5 :
    b3b_09bbbba_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_6 :
    b3b_09bbbba_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_7 :
    b3b_09bbbba_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_8 :
    b3b_09bbbba_odBoxOk 9
      ⟨168, 169, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_9 :
    b3b_09bbbba_odBoxOk 9
      ⟨169, 170, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_10 :
    b3b_09bbbba_odBoxOk 9
      ⟨170, 171, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_11 :
    b3b_09bbbba_odBoxOk 9
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_12 :
    b3b_09bbbba_odBoxOk 9
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_13 :
    b3b_09bbbba_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_14 :
    b3b_09bbbba_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_15 :
    b3b_09bbbba_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_16 :
    b3b_09bbbba_odBoxOk 9
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_17 :
    b3b_09bbbba_odBoxOk 9
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_18 :
    b3b_09bbbba_odBoxOk 9
      ⟨89, 90, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_19 :
    b3b_09bbbba_odBoxOk 9
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_20 :
    b3b_09bbbba_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_21 :
    b3b_09bbbba_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_22 :
    b3b_09bbbba_odBoxOk 9
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_23 :
    b3b_09bbbba_odBoxOk 9
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_24 :
    b3b_09bbbba_odBoxOk 9
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_25 :
    b3b_09bbbba_odBoxOk 9
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_26 :
    b3b_09bbbba_odBoxOk 9
      ⟨97, 99, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_27 :
    b3b_09bbbba_odBoxOk 9
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_28 :
    b3b_09bbbba_odBoxOk 9
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_29 :
    b3b_09bbbba_odBoxOk 9
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_30 :
    b3b_09bbbba_odBoxOk 9
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_31 :
    b3b_09bbbba_odBoxOk 9
      ⟨107, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_32 :
    b3b_09bbbba_odBoxOk 9
      ⟨109, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_33 :
    b3b_09bbbba_odBoxOk 9
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_34 :
    b3b_09bbbba_odBoxOk 9
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_35 :
    b3b_09bbbba_odBoxOk 9
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_36 :
    b3b_09bbbba_odBoxOk 9
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_37 :
    b3b_09bbbba_odBoxOk 9
      ⟨119, 123, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_38 :
    b3b_09bbbba_odBoxOk 9
      ⟨123, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_39 :
    b3b_09bbbba_odBoxOk 9
      ⟨127, 131, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_40 :
    b3b_09bbbba_odBoxOk 9
      ⟨131, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_41 :
    b3b_09bbbba_odBoxOk 9
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_42 :
    b3b_09bbbba_odBoxOk 9
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_43 :
    b3b_09bbbba_odBoxOk 9
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_44 :
    b3b_09bbbba_odBoxOk 9
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_45 :
    b3b_09bbbba_odBoxOk 9
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_46 :
    b3b_09bbbba_odBoxOk 9
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_47 :
    b3b_09bbbba_odBoxOk 9
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_48 :
    b3b_09bbbba_odBoxOk 9
      ⟨163, 167, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_49 :
    b3b_09bbbba_odBoxOk 9
      ⟨167, 171, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_50 :
    b3b_09bbbba_odBoxOk 9
      ⟨171, 179, 8, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_51 :
    b3b_09bbbba_odBoxOk 9
      ⟨179, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_52 :
    b3b_09bbbba_odBoxOk 9
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_53 :
    b3b_09bbbba_odBoxOk 9
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_54 :
    b3b_09bbbba_odBoxOk 9
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_55 :
    b3b_09bbbba_odBoxOk 9
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_56 :
    b3b_09bbbba_odBoxOk 9
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_57 :
    b3b_09bbbba_odBoxOk 9
      ⟨227, 235, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_58 :
    b3b_09bbbba_odBoxOk 9
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_59 :
    b3b_09bbbba_odBoxOk 9
      ⟨243, 251, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_60 :
    b3b_09bbbba_odBoxOk 9
      ⟨251, 259, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_61 :
    b3b_09bbbba_odBoxOk 9
      ⟨259, 267, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_62 :
    b3b_09bbbba_odBoxOk 9
      ⟨267, 275, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_63 :
    b3b_09bbbba_odBoxOk 9
      ⟨275, 291, 8, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_64 :
    b3b_09bbbba_odBoxOk 9
      ⟨291, 307, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_65 :
    b3b_09bbbba_odBoxOk 9
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_66 :
    b3b_09bbbba_odBoxOk 9
      ⟨323, 339, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_67 :
    b3b_09bbbba_odBoxOk 9
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_68 :
    b3b_09bbbba_odBoxOk 9
      ⟨710, 739, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od9_69 :
    b3b_09bbbba_odBoxOk 9
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbbba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 9
      48 1 10 1 b3b_09bbbba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od9_69 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbbba_od10_0 :
    b3b_09bbbba_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_1 :
    b3b_09bbbba_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_2 :
    b3b_09bbbba_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_3 :
    b3b_09bbbba_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_4 :
    b3b_09bbbba_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_5 :
    b3b_09bbbba_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_6 :
    b3b_09bbbba_odBoxOk 10
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_7 :
    b3b_09bbbba_odBoxOk 10
      ⟨95, 97, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_8 :
    b3b_09bbbba_odBoxOk 10
      ⟨97, 99, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_9 :
    b3b_09bbbba_odBoxOk 10
      ⟨99, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_10 :
    b3b_09bbbba_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_11 :
    b3b_09bbbba_odBoxOk 10
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_12 :
    b3b_09bbbba_odBoxOk 10
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_13 :
    b3b_09bbbba_odBoxOk 10
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_14 :
    b3b_09bbbba_odBoxOk 10
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_15 :
    b3b_09bbbba_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_16 :
    b3b_09bbbba_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_17 :
    b3b_09bbbba_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_18 :
    b3b_09bbbba_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_19 :
    b3b_09bbbba_odBoxOk 10
      ⟨119, 123, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_20 :
    b3b_09bbbba_odBoxOk 10
      ⟨123, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_21 :
    b3b_09bbbba_odBoxOk 10
      ⟨127, 131, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_22 :
    b3b_09bbbba_odBoxOk 10
      ⟨131, 135, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_23 :
    b3b_09bbbba_odBoxOk 10
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_24 :
    b3b_09bbbba_odBoxOk 10
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_25 :
    b3b_09bbbba_odBoxOk 10
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_26 :
    b3b_09bbbba_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_27 :
    b3b_09bbbba_odBoxOk 10
      ⟨151, 159, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_28 :
    b3b_09bbbba_odBoxOk 10
      ⟨159, 167, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_29 :
    b3b_09bbbba_odBoxOk 10
      ⟨167, 175, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_30 :
    b3b_09bbbba_odBoxOk 10
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_31 :
    b3b_09bbbba_odBoxOk 10
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_32 :
    b3b_09bbbba_odBoxOk 10
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_33 :
    b3b_09bbbba_odBoxOk 10
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_34 :
    b3b_09bbbba_odBoxOk 10
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_35 :
    b3b_09bbbba_odBoxOk 10
      ⟨215, 231, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_36 :
    b3b_09bbbba_odBoxOk 10
      ⟨231, 247, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_37 :
    b3b_09bbbba_odBoxOk 10
      ⟨247, 263, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_38 :
    b3b_09bbbba_odBoxOk 10
      ⟨263, 279, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_39 :
    b3b_09bbbba_odBoxOk 10
      ⟨279, 295, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_40 :
    b3b_09bbbba_odBoxOk 10
      ⟨295, 311, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_41 :
    b3b_09bbbba_odBoxOk 10
      ⟨311, 327, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_42 :
    b3b_09bbbba_odBoxOk 10
      ⟨327, 359, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od10_43 :
    b3b_09bbbba_odBoxOk 10
      ⟨359, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbbba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 10
      48 1 11 1 b3b_09bbbba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od10_43 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
